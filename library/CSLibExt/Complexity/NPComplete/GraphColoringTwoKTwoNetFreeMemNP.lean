/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH K-COLORABILITY on (2K₂, net)-free graphs belongs to NP

The vertex count is binary, so enumerating all vertices need not take polynomial time.
Neither forbidden graph has isolated vertices: every image of a vertex under an embedding
must occur in the edge list. We search only those endpoints, with one nested frame scan per
vertex of the fixed pattern. The verifier checks the two exclusions and the bounds on K in
addition to the ordinary sparse GRAPH COLORING certificate, with no extra witness bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.Decoded
open GraphColoring (GraphColoringInstance Graph graphColoringDec)

/-! ## Polynomial tests with a decoded edge list -/

-- The decoded input grows by one edge at each nested scan. `E` reads the original edge list.
variable {Γ : Type} [BitstringEncoding Γ] {E : Γ → List (ℕ × ℕ)}

private theorem test_iff_const {P : Γ → Prop} (hp : Test P) (A : Prop) :
    Test fun x => (P x ↔ A) := by
  by_cases h : A
  · simpa [h] using hp
  · simpa [h] using hp.not

private theorem test_each {V : Type} [Finite V] {R : Γ → V → Prop}
    (h : ∀ v, Test fun x => R x v) : Test fun x => ∀ v, R x v := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ S : Finset V, Test fun x => ∀ v ∈ S, R x v by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Test.eq (Γ := Γ) (.const 0) (.const 0)
  | insert v _ _ ih => simpa only [Finset.forall_mem_insert] using (h v).and ih

private theorem test_mem_edge (hE : Readable E) {a b : Γ → ℕ} (ha : Readable a)
    (hb : Readable b) : Test fun x => (a x, b x) ∈ E x := by
  simpa using Test.ex (R := fun x e => a x = e.1 ∧ b x = e.2) hE
    ((Test.eq ha.lift Readable.input.snd.fst).and (Test.eq hb.lift Readable.input.snd.snd))

/-! ## Searching for a fixed pattern -/

variable {V : Type} (H : SimpleGraph V)

-- The two equivalences impose injectivity and preservation of adjacency in both directions.
private def Matches (f : V → ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ u v, (f u = f v ↔ u = v) ∧
    ((f u ≠ f v ∧ ((f u, f v) ∈ es ∨ (f v, f u) ∈ es)) ↔ H.Adj u v)

private theorem checks_matches [Finite V] (hE : Readable E) (g : Γ → V → ℕ)
    (hg : ∀ v, Readable fun x => g x v) : Test fun x => Matches H (g x) (E x) := by
  unfold Matches
  refine test_each fun u => test_each fun v => ?_
  have he := Test.eq (hg u) (hg v)
  have ha := (test_mem_edge hE (hg u) (hg v)).or (test_mem_edge hE (hg v) (hg u))
  exact (test_iff_const he (u = v)).and (test_iff_const (he.not.and ha) (H.Adj u v))

-- Choose images for S among the endpoints; the other images have already been assigned by g.
private def Search (S : Finset V) (g : V → ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ S, ∃ e ∈ es, f v = e.1 ∨ f v = e.2) ∧
    (∀ v ∉ S, f v = g v) ∧ Matches H f es

private theorem search_insert [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S)
    (g : V → ℕ) (es : List (ℕ × ℕ)) :
    Search H (insert v S) g es ↔ ∃ e ∈ es,
      Search H S (Function.update g v e.1) es ∨ Search H S (Function.update g v e.2) es := by
  constructor
  · rintro ⟨f, h, hg, hm⟩
    obtain ⟨e, he, hve⟩ := h v (Finset.mem_insert_self ..)
    have hf : Search H S (Function.update g v (f v)) es := by
      refine ⟨f, fun u hu => h u (Finset.mem_insert_of_mem hu), ?_, hm⟩
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      · rw [Function.update_of_ne huv]
        exact hg u (by simp [huv, hu])
    refine ⟨e, he, ?_⟩
    rcases hve with h₁ | h₂
    · exact Or.inl (h₁ ▸ hf)
    · exact Or.inr (h₂ ▸ hf)
  · rintro ⟨e, he, h⟩
    suffices ∀ z, (z = e.1 ∨ z = e.2) → Search H S (Function.update g v z) es →
        Search H (insert v S) g es from
      h.elim (this _ (.inl rfl)) (this _ (.inr rfl))
    rintro z hz ⟨f, hf, hg, hm⟩
    refine ⟨f, (Finset.forall_mem_insert ..).mpr ⟨⟨e, he, ?_⟩, hf⟩, ?_, hm⟩
    · rwa [hg v hv, Function.update_self]
    · intro u hu
      simp only [Finset.mem_insert, not_or] at hu
      rw [hg u hu.2, Function.update_of_ne hu.1]

private theorem checks_search [Finite V] (S : Finset V) (hE : Readable E)
    (g : Γ → V → ℕ) (hg : ∀ v, Readable fun x => g x v) :
    Test fun x => Search H S (g x) (E x) := by
  classical
  induction S using Finset.induction_on generalizing Γ with
  | empty => simpa [Search, ← funext_iff] using checks_matches H hE g hg
  | @insert v S hv ih =>
    simp only [search_insert H hv]
    have step {a : Γ × (ℕ × ℕ) → ℕ} (ha : Readable a) :
        Test fun t => Search H S (Function.update (g t.1) v (a t)) (E t.1) := by
      apply ih hE.lift (fun t => Function.update (g t.1) v (a t))
      intro u
      by_cases huv : u = v
      · simpa [huv] using ha
      · simpa [huv] using (hg u).lift (β := ℕ × ℕ)
    exact Test.ex hE ((step Readable.input.snd.fst).or (step Readable.input.snd.snd))

-- On a well-formed graph the endpoints are all in range. Conversely, the hypothesis on H
-- guarantees that the image of each pattern vertex really is an endpoint.
private theorem search_iff [Fintype V] (hne : ∀ v, ∃ w, H.Adj v w)
    {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    Search H Finset.univ (fun _ => 0) i.2.1 ↔ H.IsIndContained (Graph i) := by
  constructor
  · rintro ⟨f, hf, -, hm⟩
    have hlt (v : V) : f v < i.1 := by
      obtain ⟨e, he, h⟩ := hf v (Finset.mem_univ _)
      obtain ⟨hu, hv, -⟩ := hw.2 e he
      rcases h with h | h <;> rwa [h]
    let g : V → Fin i.1 := fun v => ⟨f v, hlt v⟩
    refine ⟨⟨⟨g, fun u v h => (hm u v).1.mp (congrArg Fin.val h)⟩, ?_⟩⟩
    intro u v
    change (Graph i).Adj (g u) (g v) ↔ H.Adj u v
    simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      Fin.ext_iff, g] using (hm u v).2
  · rintro ⟨g⟩
    refine ⟨fun v => (g v).val, ?_, by simp, ?_⟩
    · intro v _
      obtain ⟨w, hw⟩ := hne v
      have ha := g.map_adj_iff.mpr hw
      change g v ≠ g w ∧ (((g v).val, (g w).val) ∈ i.2.1 ∨
        ((g w).val, (g v).val) ∈ i.2.1) at ha
      rcases ha.2 with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    · intro u v
      refine ⟨⟨fun h => g.injective (Fin.ext h), fun h => h ▸ rfl⟩, ?_⟩
      simpa only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
        Fin.ext_iff] using (g.map_adj_iff (v := u) (w := v))

private theorem twoKTwo_neighbors : ∀ v, ∃ w, twoKTwo.Adj v w := by
  have h : ∀ v : Fin 2, ∃ w, (SimpleGraph.pathGraph 2).Adj v w := by
    simp only [SimpleGraph.pathGraph_adj]
    decide
  rintro (v | v)
  · obtain ⟨w, hw⟩ := h v
    exact ⟨.inl w, SimpleGraph.sum_adj_inl.mpr hw⟩
  · obtain ⟨w, hw⟩ := h v
    exact ⟨.inr w, SimpleGraph.sum_adj_inr.mpr hw⟩

private theorem net_neighbors : ∀ v, ∃ w, net.Adj v w := by
  simp only [net, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-! ## Adding the restrictions to the coloring verifier -/

private theorem restriction_test : ∃ b : List Bool → Bool, IsPolyTime b ∧ ∀ x,
    graphColoringTwoKTwoNetFreeDec x = true ↔ graphColoringDec x = true ∧ b x = true := by
  have hE : Readable (fun i : GraphColoringInstance => i.2.1) := Readable.input.snd.fst
  have hK : Readable (fun i : GraphColoringInstance => i.2.2) := Readable.input.snd.snd
  have bounds := (Test.lt (.const 0) hK).and (Test.le hK Readable.input.fst)
  have noTwo := (checks_search twoKTwo Finset.univ hE (fun _ _ => 0) (fun _ => .const 0)).not
  have noNet := (checks_search net Finset.univ hE (fun _ _ => 0) (fun _ => .const 0)).not
  obtain ⟨b, hb, htest⟩ := bounds.and (noTwo.and noNet)
  refine ⟨b, hb, fun x => ?_⟩
  unfold graphColoringTwoKTwoNetFreeDec graphColoringDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq]
    unfold WellFormed
    by_cases hw : GraphColoring.WellFormed i
    · simp only [htest x i hd, search_iff twoKTwo twoKTwo_neighbors hw,
        search_iff net net_neighbors hw]
      tauto
    · simp [hw]

/-- **GRAPH K-COLORABILITY ON (2K₂, NET)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringTwoKTwoNetFree_mem_NP :
    graphColoringTwoKTwoNetFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨b, hb, htest⟩ := restriction_test
  obtain ⟨p, v, hv, hv'⟩ := GraphColoring.Verification.graphColoringDec_mem_NP
  refine ⟨p, _, Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hv
    (Cslib.Complexity.isPolyTime_fst.comp hb), ?_⟩
  intro x
  rw [htest, hv']
  simp only [Function.comp_apply, Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
