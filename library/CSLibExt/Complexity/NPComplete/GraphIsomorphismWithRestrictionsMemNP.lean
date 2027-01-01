/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Logic.Equiv.Fintype

/-!
# GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP

The binary vertex count can be exponentially large. The witness lists only assignments
covering the first graph's edge endpoints, the preimages of the second graph's edge
endpoints and the restricted sources. The two projections of the distinct rows are
injections; extending one to the other by a permutation leaves only isolated vertices
with no restrictions on their images to be matched.

The verifier uses bounded quantification over decoded lists. The shared checks carry the
raw encoding of the current context through each loop, so even noncanonical encodings
are checked by value.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests

private abbrev Table := List (ℕ × ℕ)

private def Valid (i : GraphIsomorphismWithRestrictionsInstance) (t : Table) : Prop :=
  (∀ p ∈ t, p.1 < i.1 ∧ p.2 < i.1 ∧ p ∉ i.2.2.2) ∧
  (∀ p ∈ t, ∀ q ∈ t, (p.1 = q.1 ↔ p.2 = q.2) ∧
    (joins i.2.1 p.1 q.1 ↔ joins i.2.2.1 p.2 q.2)) ∧
  (∀ e ∈ i.2.1, (∃ p ∈ t, p.1 = e.1) ∧ (∃ p ∈ t, p.1 = e.2)) ∧
  (∀ e ∈ i.2.2.1, (∃ p ∈ t, p.2 = e.1) ∧ (∃ p ∈ t, p.2 = e.2)) ∧
  ∀ r ∈ i.2.2.2, ∃ p ∈ t, p.1 = r.1

/-! ### Polynomial-time checks on decoded values -/

-- Colour each vertex by itself, using the edge list as the colour pairs.
private theorem Checks.graph {α : Type} [BitstringEncoding α] {n : α → ℕ} {l : α → Table}
    (hn : Reads n) (hl : Reads l) : Checks fun a => GraphColoring.WellFormed (n a, l a, n a) := by
  have h (k : ℕ) (es : Table) : GraphColoring.Verification.ok k k es es = true ↔
      GraphColoring.WellFormed (k, es, k) :=
    ⟨fun h => (GraphColoring.Verification.sound h).1, InducedPath.ok_self⟩
  simpa only [h] using Checks.colour hn hl hl

private theorem checks_valid : Checks fun z : GraphIsomorphismWithRestrictionsInstance × Table =>
    WellFormed z.1 ∧ Valid z.1 z.2 := by
  unfold WellFormed Valid
  simp only [iff_iff_implies_and_implies]
  refine Checks.and (Checks.and (Checks.graph Reads.self.fst.fst Reads.self.fst.snd.fst)
    (Checks.and (Checks.graph Reads.self.fst.fst Reads.self.fst.snd.snd.fst) ?_)) ?_
  all_goals repeat' first
    | apply Checks.joins
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.edge
    | apply Checks.lt
    | apply Checks.eq
    | apply Checks.imp
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd

/-! ### Extending the certificate -/

private theorem covered {es : Table} {P : ℕ → Prop}
    (h : ∀ e ∈ es, P e.1 ∧ P e.2) {u v : ℕ} (he : joins es u v) : P u ∧ P v := by
  rcases he.2 with huv | hvu
  · exact h _ huv
  · exact (h _ hvu).symm

private theorem valid_sound {i : GraphIsomorphismWithRestrictionsInstance} {t : Table}
    (h : Valid i t) : GraphIsomorphismWithRestrictionsFeasible i := by
  obtain ⟨hb, hp, he₁, he₂, hr⟩ := h
  let S := t.toFinset
  have mem (p : S) : p.val ∈ t := List.mem_toFinset.mp p.property
  let f : S → Fin i.1 := fun p => ⟨p.val.1, (hb _ (mem p)).1⟩
  let g : S → Fin i.1 := fun p => ⟨p.val.2, (hb _ (mem p)).2.1⟩
  have hf : Function.Injective f := by
    intro p q he
    have e : p.val.1 = q.val.1 := congrArg Fin.val he
    exact Subtype.ext (Prod.ext e ((hp _ (mem p) _ (mem q)).1.mp e))
  have hg : Function.Injective g := by
    intro p q he
    have e : p.val.2 = q.val.2 := congrArg Fin.val he
    exact Subtype.ext (Prod.ext ((hp _ (mem p) _ (mem q)).1.mpr e) e)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have row (p : ℕ × ℕ) (hm : p ∈ t) (u : Fin i.1) : p.1 = u.val ↔ p.2 = (σ u).val := by
    let a : S := ⟨p, List.mem_toFinset.mpr hm⟩
    change (f a).val = u.val ↔ (g a).val = (σ u).val
    rw [← hσ, Fin.val_inj, Fin.val_inj, σ.injective.eq_iff]
  have onTable (u v : Fin i.1) (hu : ∃ p ∈ t, p.1 = u.val) (hv : ∃ p ∈ t, p.1 = v.val) :
      joins i.2.1 u.val v.val ↔ joins i.2.2.1 (σ u).val (σ v).val := by
    obtain ⟨p, hm, hu⟩ := hu
    obtain ⟨q, hn, hv⟩ := hv
    simpa only [hu, hv, (row p hm u).mp hu, (row q hn v).mp hv] using (hp p hm q hn).2
  have iso : ∀ u v, (Graph₂ i).Adj (σ u) (σ v) ↔ (Graph₁ i).Adj u v := by
    intro u v
    rw [Graph₁, Graph₂, ← joins_iff, ← joins_iff]
    constructor
    · intro h₂
      have back (w : Fin i.1) (hw : ∃ p ∈ t, p.2 = (σ w).val) : ∃ p ∈ t, p.1 = w.val := by
        obtain ⟨p, hm, he⟩ := hw
        exact ⟨p, hm, (row p hm w).mpr he⟩
      obtain ⟨hu, hv⟩ := covered (P := fun a => ∃ p ∈ t, p.2 = a) he₂ h₂
      exact (onTable u v (back u hu) (back v hv)).mpr h₂
    · intro h₁
      obtain ⟨hu, hv⟩ := covered (P := fun a => ∃ p ∈ t, p.1 = a) he₁ h₁
      exact (onTable u v hu hv).mp h₁
  refine ⟨⟨σ, fun {u v} => iso u v⟩, fun u hu => ?_⟩
  change (u.val, (σ u).val) ∈ i.2.2.2 at hu
  obtain ⟨p, hm, he⟩ := hr _ hu
  have eq : p = (u.val, (σ u).val) := Prod.ext he ((row p hm u).mp he)
  exact (hb p hm).2.2 (eq.symm ▸ hu)

/-! ### Constructing a sparse table -/

private theorem valid_complete {i : GraphIsomorphismWithRestrictionsInstance}
    (hw : WellFormed i) (h : GraphIsomorphismWithRestrictionsFeasible i) :
    ∃ t : Table, Valid i t ∧ t.length ≤ 2 * i.2.1.length + 2 * i.2.2.1.length + i.2.2.2.length := by
  obtain ⟨π, hπ⟩ := h
  let A := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd ++ i.2.2.2.map Prod.fst
  let B := i.2.2.1.map Prod.fst ++ i.2.2.1.map Prod.snd
  let vertices := fun l : List ℕ => l.filterMap fun x => if hx : x < i.1 then
    some (⟨x, hx⟩ : Fin i.1) else none
  have vertex {x : ℕ} (hx : x < i.1) {l : List ℕ} (hm : x ∈ l) :
      (⟨x, hx⟩ : Fin i.1) ∈ vertices l := List.mem_filterMap.mpr ⟨x, hm, by simp [hx]⟩
  let sources := vertices A ++ (vertices B).map π.symm
  let t := sources.map fun u => (u.val, (π u).val)
  have first {x : ℕ} (hx : x < i.1) (hm : x ∈ A) : ∃ p ∈ t, p.1 = x :=
    ⟨_, List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_append_left _ (vertex hx hm), rfl⟩, rfl⟩
  have second {y : ℕ} (hy : y < i.1) (hm : y ∈ B) : ∃ p ∈ t, p.2 = y := by
    let v : Fin i.1 := ⟨y, hy⟩
    have hs : π.symm v ∈ sources := List.mem_append_right _ (List.mem_map_of_mem (vertex hy hm))
    exact ⟨_, List.mem_map.mpr ⟨π.symm v, hs, rfl⟩, congrArg Fin.val (π.apply_symm_apply v)⟩
  refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hm
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨u.isLt, (π u).isLt, hπ u⟩
  · intro p hm q hn
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hn
    refine ⟨by simp only [Fin.val_inj, π.injective.eq_iff], ?_⟩
    exact (joins_iff u v).trans (π.map_rel_iff.symm.trans (joins_iff (π u) (π v)).symm)
  · intro e he
    exact ⟨first (hw.1.2 e he).1 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem he))), first (hw.1.2 e he).2.1 (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem he)))⟩
  · intro e he
    exact ⟨second (hw.2.1.2 e he).1 (List.mem_append_left _ (List.mem_map_of_mem he)),
      second (hw.2.1.2 e he).2.1 (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · intro r hr
    exact first (hw.2.2 r hr).1 (List.mem_append_right _ (List.mem_map_of_mem hr))
  · have len (l : List ℕ) : (vertices l).length ≤ l.length := List.length_filterMap_le ..
    have hlen := Nat.add_le_add (len A) (len B)
    simp only [t, sources, A, B, List.length_map, List.length_append] at hlen ⊢
    omega

/-! ### Size bound and verification on arbitrary bit strings -/

private theorem table_bound {x : List Bool} {i : GraphIsomorphismWithRestrictionsInstance}
    (hx : bitDecode x = some i) {t : Table} (ht : Valid i t)
    (hlen : t.length ≤ 2 * i.2.1.length + 2 * i.2.2.1.length + i.2.2.2.length) :
    (bitEncode t).length ≤ 12 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, F, R⟩ := i
  obtain ⟨N, rest, rfl, hN, hrest⟩ := decoded_pair_parts hx
  obtain ⟨U, rest', rfl, hU, hrest'⟩ := decoded_pair_parts hrest
  obtain ⟨V, W, rfl, hV, hW⟩ := decoded_pair_parts hrest'
  have hn : n.size ≤ N.length + 1 := by
    rw [← (Option.some.inj hN : decodeNat N = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le N
  have hs (p : ℕ × ℕ) (hp : p ∈ t) : (bitEncode p).length ≤ 3 * n.size + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ : p.1.size ≤ n.size := Nat.size_le_size (ht.1 p hp).1.le
    have h₂ : p.2.size ≤ n.size := Nat.size_le_size (ht.1 p hp).2.1.le
    omega
  apply (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le hs).trans
  have hE := decoded_list_length_le hU
  have hF := decoded_list_length_le hV
  have hR := decoded_list_length_le hW
  dsimp only at hlen
  simp only [List.length_append, length_delimit]
  set m := 2 * N.length + 1 + (2 * U.length + 1 + (2 * V.length + 1 + W.length))
  have h : t.length * (2 * (3 * n.size + 1) + 1) ≤ (2 * m) * (6 * m + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphIsomorphismWithRestrictions_mem_NP :
    graphIsomorphismWithRestrictionsDec ∈ Cslib.Complexity.NP := by
  classical
  have ht : PolyDecodable Table :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht (polyDecodable_prod ht ht))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ GraphIsomorphismWithRestrictionsFeasible i)
    (check := fun i t => WellFormed i ∧ Valid i t) hi ht (Polynomial.C 12 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checks_valid (fun _ _ h => ⟨h.1, valid_sound h.2⟩) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := GraphIsomorphismWithRestrictionsInstance) x <;>
      simp [graphIsomorphismWithRestrictionsDec, hx]
  · obtain ⟨t, ht, hl⟩ := valid_complete h.1 h.2
    exact ⟨t, ⟨h.1, ht⟩, by simpa using table_bound hx ht hl⟩

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
