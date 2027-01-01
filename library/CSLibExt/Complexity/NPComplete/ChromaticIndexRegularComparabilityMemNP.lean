/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Internal.EdgeListCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# CHROMATIC INDEX of k-regular comparability graphs belongs to NP

Proves `chromaticIndexRegularComparability_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
  (ChromaticIndexRegularInstance Graph ChromaticIndexRegularFeasible)
open MetaMathlibExt.Complexity.NPComplete.Internal.EdgeListCertificates
  (Row edge Simple edge_lt bits_le)

/-! ### The check on decoded data -/

-- The pairs `p` and `q` share an endpoint.
private def Meet (p q : ℕ × ℕ) : Prop := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

-- Each certificate row `((u, v), c)` gives an orientation and a color for an edge.
-- Check simplicity and the degree sum directly on the instance.
private def Good (k n : ℕ) (es : List (ℕ × ℕ)) (rs : List Row) : Prop :=
  Simple n es ∧ 2 * es.length = k * n ∧
    (∀ e ∈ es, ∃ r ∈ rs, (r.1 = e ∨ r.1 = (e.2, e.1)) ∧ r.2 < k) ∧
    (∀ r ∈ rs, edge es r.1.1 r.1.2) ∧ (∀ r ∈ rs, ∀ s ∈ rs, s.1 ≠ (r.1.2, r.1.1)) ∧
    (∀ r ∈ rs, ∀ s ∈ rs, r.1.2 = s.1.1 → r.1.1 ≠ s.1.2 → ∃ t ∈ rs, t.1 = (r.1.1, s.1.2)) ∧
    ∀ r ∈ rs, ∀ s ∈ rs, r.2 = s.2 → r.1 ≠ s.1 → ¬Meet r.1 s.1

private instance decidableGood (k n : ℕ) (es : List (ℕ × ℕ)) (rs : List Row) :
    Decidable (Good k n es rs) := by
  unfold Good Simple edge Meet
  infer_instance

private def check (k : ℕ) (z : ChromaticIndexRegularInstance × List Row) : Bool :=
  decide (Good k z.1.1 z.1.2 z.2)

private theorem polyCheck (k : ℕ) : PolyRaw (check k) := by
  unfold check Good Simple edge Meet
  -- Turn bounded quantifiers into list operations before rewriting the remaining implications.
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and,
    ← List.dedup_eq_self]
  simp only [imp_iff_not_or, ne_eq, Bool.decide_or, decide_not, List.decide_exists_mem]
  fun_prop

private theorem graph_adj {n : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es)).Adj u v ↔ u ≠ v ∧ edge es u v :=
  Iff.rfl

-- A simple edge list has one edge of the graph per entry.
private theorem card_edges {n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    [Fintype (Graph (n, es)).edgeSet] : (Graph (n, es)).edgeFinset.card = es.length := by
  classical
  obtain ⟨hnd, hw⟩ := hs
  let g : {e // e ∈ es.toFinset} → Sym2 (Fin n) := fun e =>
    have h := hw e.1 (List.mem_toFinset.mp e.2)
    s(⟨e.1.1, h.1⟩, ⟨e.1.2, h.2.1⟩)
  have hinj : Function.Injective g := by
    rintro ⟨⟨a, b⟩, h₁⟩ ⟨⟨c, d⟩, h₂⟩ h
    simp only [g, Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((hw _ (List.mem_toFinset.mp h₁)).2.2.2 (List.mem_toFinset.mp h₂)).elim
  have hset : (Graph (n, es)).edgeFinset = Finset.univ.image g := by
    ext x
    induction x using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases ((graph_adj u v).mp h).2 with h' | h'
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, rfl⟩
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨e, he⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h]
        have h' := hw e (List.mem_toFinset.mp he)
        exact (graph_adj _ _).mpr ⟨fun e' => h'.2.2.1 (congrArg Fin.val e'),
          Or.inl (List.mem_toFinset.mp he)⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

-- A proper edge coloring with `k` colors and a degree sum of `k n` make the graph `k`-regular.
private theorem regular_of {k n : ℕ} {es : List (ℕ × ℕ)} (hs : Simple n es)
    (hc : (Graph (n, es)).lineGraph.Colorable k) (hsum : 2 * es.length = k * n)
    [DecidableRel (Graph (n, es)).Adj] :
    ∀ v, (Graph (n, es)).degree v = k := by
  let G := Graph (n, es)
  obtain ⟨c⟩ := hc
  have hle : ∀ v ∈ (Finset.univ : Finset (Fin n)), G.degree v ≤ k := by
    intro v _
    let f : G.incidenceSet v → Fin k := fun e => c ⟨e.val, e.property.1⟩
    have hf : Function.Injective f := by
      intro e e' he
      by_contra hne
      refine c.valid (v := ⟨e.val, e.property.1⟩) (w := ⟨e'.val, e'.property.1⟩) ?_ he
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h => hne (Subtype.ext (Subtype.mk.inj h)), v, e.property.2, e'.property.2⟩
    have := Fintype.card_le_of_injective f hf
    rwa [SimpleGraph.card_incidenceSet_eq_degree, Fintype.card_fin] at this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by
    rw [G.sum_degrees_eq_twice_card_edges, card_edges hs, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm])
  exact fun v => heq v (Finset.mem_univ v)

/-! ### Soundness -/

-- Each edge of the graph has a row with a color below `k` whose pair lists its endpoints.
private theorem row_of_edge {k n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (hcov : ∀ e ∈ es, ∃ r ∈ rs, (r.1 = e ∨ r.1 = (e.2, e.1)) ∧ r.2 < k)
    (e : (Graph (n, es)).edgeSet) :
    ∃ r ∈ rs, r.2 < k ∧ ∀ v : Fin n, v ∈ (e : Sym2 (Fin n)) ↔ (v.val = r.1.1 ∨ v.val = r.1.2) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab := ((graph_adj a b).mp ((SimpleGraph.mem_edgeSet _).mp he)).2
    have key : ∀ p ∈ es, (p = (a.val, b.val) ∨ p = (b.val, a.val)) →
        ∃ r ∈ rs, r.2 < k ∧ ∀ v : Fin n, v ∈ s(a, b) ↔ (v.val = r.1.1 ∨ v.val = r.1.2) := by
      intro p hp hpe
      obtain ⟨r, hr, hre, hrk⟩ := hcov p hp
      refine ⟨r, hr, hrk, fun v => ?_⟩
      rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]
      rcases hpe with rfl | rfl <;> rcases hre with h | h <;> rw [h] <;> simp only <;> tauto
    rcases hab with h | h
    · exact key _ h (Or.inl rfl)
    · exact key _ h (Or.inr rfl)

private theorem good_sound {k n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (h : Good k n es rs) :
    WellFormed k (n, es) ∧ ChromaticIndexRegularFeasible k (n, es) := by
  classical
  obtain ⟨hs, hsum, hcov, hadj, hanti, htrans, hcomp⟩ := h
  -- The coloring: each edge takes the color of a row listing it.
  choose row hrow hrk hmem using row_of_edge (n := n) hcov
  have hfeas : ChromaticIndexRegularFeasible k (n, es) := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => ⟨(row e).2, hrk e⟩) fun {e f} hef => ?_⟩
    intro hcol
    obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    have hc : (row e).2 = (row f).2 := congrArg Fin.val hcol
    have hp : (row e).1 ≠ (row f).1 := by
      intro hp
      apply hne
      apply Subtype.ext
      ext w
      rw [hmem e w, hmem f w, hp]
    refine hcomp _ (hrow e) _ (hrow f) hc hp ?_
    rcases (hmem e v).mp hve with h1 | h1 <;> rcases (hmem f v).mp hvf with h2 | h2 <;>
      simp only [Meet] <;> omega
  refine ⟨⟨⟨hs, regular_of hs hfeas hsum⟩, ?_⟩, hfeas⟩
  · -- The comparability order: the pairs of the rows.
    let r : Fin n → Fin n → Prop := fun u v => ∃ t ∈ rs, t.1 = (u.val, v.val)
    have hirr : ∀ u, ¬r u u := fun u ⟨t, ht, he⟩ => by
      have := (edge_lt hs (hadj t ht)).2.2
      rw [he] at this
      exact this rfl
    have hstrict : IsStrictOrder (Fin n) r :=
      { irrefl := hirr
        trans := fun a b c ⟨t, ht, hte⟩ ⟨t', ht', hte'⟩ => by
          by_cases hac : a = c
          · subst hac
            exact absurd (by rw [hte, hte']) (hanti t ht t' ht')
          · obtain ⟨t'', ht'', he⟩ := htrans t ht t' ht' (by rw [hte, hte'])
              (by rw [hte, hte']; exact fun h => hac (Fin.ext h))
            exact ⟨t'', ht'', by rw [he, hte, hte']⟩ }
    refine ⟨r, hstrict, fun u v => ?_⟩
    rw [graph_adj]
    constructor
    · rintro ⟨-, h⟩
      have key : ∀ p ∈ es, (p = (u.val, v.val) ∨ p = (v.val, u.val)) → r u v ∨ r v u := by
        intro p hp hpe
        obtain ⟨t, ht, hte, -⟩ := hcov p hp
        rcases hpe with rfl | rfl <;> rcases hte with h' | h'
        · exact Or.inl ⟨t, ht, h'⟩
        · exact Or.inr ⟨t, ht, h'⟩
        · exact Or.inr ⟨t, ht, h'⟩
        · exact Or.inl ⟨t, ht, h'⟩
      rcases h with h | h
      · exact key _ h (Or.inl rfl)
      · exact key _ h (Or.inr rfl)
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · have h := hadj t ht
        rw [he] at h
        exact ⟨fun e => (edge_lt hs h).2.2 (congrArg Fin.val e), h⟩
      · have h := hadj t ht
        rw [he] at h
        exact ⟨fun e => (edge_lt hs h).2.2 (congrArg Fin.val e).symm, h.symm⟩

/-! ### Completeness -/

private theorem good_complete {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 2 ≤ k)
    (hw : WellFormed k (n, es)) (hf : ChromaticIndexRegularFeasible k (n, es)) :
    ∃ rs, Good k n es rs ∧ n ≤ es.length ∧ rs.length = es.length ∧
      ∀ t ∈ rs, t.1.1 < n ∧ t.1.2 < n ∧ t.2 < k := by
  classical
  obtain ⟨⟨hs, hreg⟩, ⟨r, hr, hiff⟩⟩ := hw
  set G := Graph (n, es)
  obtain ⟨c⟩ := hf
  -- The degree sum of a `k`-regular graph.
  have hsum : 2 * es.length = k * n := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [card_edges hs] at h
    rw [← h, Finset.sum_congr rfl fun v _ => (by convert hreg v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  -- The order on vertex numbers.
  let rN : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩
  have htr : ∀ a b c, rN a b → rN b c → rN a c := fun a b c ⟨ha, _, h₁⟩ ⟨_, hc, h₂⟩ =>
    ⟨ha, hc, _root_.trans h₁ h₂⟩
  have hasym : ∀ a b, rN a b → ¬rN b a := fun a b h₁ h₂ => by
    obtain ⟨ha, _, h⟩ := htr _ _ _ h₁ h₂
    exact irrefl _ h
  have hedge : ∀ a b, edge es a b ↔ rN a b ∨ rN b a := by
    intro a b
    constructor
    · intro h
      obtain ⟨ha, hb, hne⟩ := edge_lt hs h
      rcases (hiff ⟨a, ha⟩ ⟨b, hb⟩).mp
          ((graph_adj _ _).mpr ⟨fun e => hne (congrArg Fin.val e), h⟩) with h' | h'
      · exact Or.inl ⟨ha, hb, h'⟩
      · exact Or.inr ⟨hb, ha, h'⟩
    · rintro (⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
      · exact ((graph_adj _ _).mp ((hiff ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inl h))).2
      · exact ((graph_adj _ _).mp ((hiff ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inr h))).2
  let orient : ℕ × ℕ → ℕ × ℕ := fun e => if rN e.1 e.2 then e else (e.2, e.1)
  -- The graph edge of a listed pair.
  have hmemE : ∀ e (he : e ∈ es),
      s((⟨e.1, (hs.2 e he).1⟩ : Fin n), ⟨e.2, (hs.2 e he).2.1⟩) ∈ G.edgeSet := fun e he =>
    (graph_adj _ _).mpr ⟨fun h => (hs.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  let toE : {e // e ∈ es} → G.edgeSet := fun e => ⟨_, hmemE e.1 e.2⟩
  let rs : List Row := es.attach.map fun e => (orient e.1, (c (toE e)).val)
  have hrs : ∀ t ∈ rs, ∃ e : {e // e ∈ es}, t = (orient e.1, (c (toE e)).val) := by
    intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨e, rfl⟩
  have horient : ∀ e ∈ es, rN (orient e).1 (orient e).2 ∧
      (orient e = e ∨ orient e = (e.2, e.1)) := by
    intro e he
    simp only [orient]
    split_ifs with h
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨((hedge _ _).mp (Or.inl he)).resolve_left h, Or.inr rfl⟩
  have hrow : ∀ a b, rN a b → edge es a b → ∃ t ∈ rs, t.1 = (a, b) := by
    intro a b hab h
    rcases h with h | h
    · exact ⟨_, List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, rfl⟩, by simp [orient, hab]⟩
    · exact ⟨_, List.mem_map.mpr ⟨⟨_, h⟩, List.mem_attach _ _, rfl⟩,
        by simp [orient, hasym _ _ hab]⟩
  have hn : n ≤ es.length := by
    have := Nat.mul_le_mul_right n hk
    omega
  refine ⟨rs, ⟨hs, hsum, ?_, ?_, ?_, ?_, ?_⟩, hn, by simp [rs], ?_⟩
  · intro e he
    refine ⟨_, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, (horient e he).2,
      (c (toE ⟨e, he⟩)).isLt⟩
  · intro t ht
    obtain ⟨e, rfl⟩ := hrs t ht
    rcases (horient e.1 e.2).2 with h | h <;> rw [h]
    · exact Or.inl e.2
    · exact Or.inr e.2
  · intro t ht u hu hut
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    have h₁ := (horient e.1 e.2).1
    have h₂ := (horient f.1 f.2).1
    simp only at hut
    rw [hut] at h₂
    exact hasym _ _ h₁ h₂
  · intro t ht u hu h₁ h₂
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    have ha := (horient e.1 e.2).1
    have hb := (horient f.1 f.2).1
    simp only at h₁ h₂ ⊢
    rw [← h₁] at hb
    have hac := htr _ _ _ ha hb
    exact hrow _ _ hac ((hedge _ _).mpr (Or.inl hac))
  · intro t ht u hu hc hne hmeet
    obtain ⟨e, rfl⟩ := hrs t ht
    obtain ⟨f, rfl⟩ := hrs u hu
    simp only at hc hne hmeet
    have hef : toE e ≠ toE f := by
      intro h
      apply hne
      have h' := congrArg Subtype.val h
      simp only [toE, Sym2.eq_iff, Fin.mk.injEq] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show e.1 = f.1 from Prod.ext h1 h2]
      · exact absurd (show (e.1.2, e.1.1) ∈ es by rw [h1, h2]; exact f.2)
          (hs.2 _ e.2).2.2.2
    have hadjL : G.lineGraph.Adj (toE e) (toE f) := by
      refine SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, ?_⟩
      have he := (horient e.1 e.2).2
      have hf := (horient f.1 f.2).2
      have hle := hs.2 _ e.2
      have hlf := hs.2 _ f.2
      have hx : ∃ x, (x = e.1.1 ∨ x = e.1.2) ∧ (x = f.1.1 ∨ x = f.1.2) := by
        simp only [Meet] at hmeet
        rcases he with he | he <;> rcases hf with hf | hf <;> rw [he, hf] at hmeet <;>
          (try simp only at hmeet) <;>
          rcases hmeet with h | h | h | h <;>
          first
          | exact ⟨_, Or.inl rfl, by omega⟩
          | exact ⟨_, Or.inr rfl, by omega⟩
      obtain ⟨x, hxe, hxf⟩ := hx
      have hxn : x < n := by rcases hxe with rfl | rfl <;> [exact hle.1; exact hle.2.1]
      refine ⟨⟨x, hxn⟩, ?_, ?_⟩
      · simp only [toE, Sym2.mem_iff, Fin.ext_iff]
        exact hxe
      · simp only [toE, Sym2.mem_iff, Fin.ext_iff]
        exact hxf
    exact c.valid hadjL (Fin.ext hc)
  · intro t ht
    obtain ⟨e, rfl⟩ := hrs t ht
    have hle := hs.2 _ e.2
    refine ⟨?_, ?_, (c (toE e)).isLt⟩ <;> rcases (horient e.1 e.2).2 with h | h <;> rw [h] <;>
      simp [hle.1, hle.2.1]

/-! ### The certificate bound and membership -/

private noncomputable def bound (k : ℕ) : Polynomial ℕ :=
  Polynomial.X * (12 * Polynomial.X + Polynomial.C (2 * k + 7))

-- The witness constructed by `good_complete` has one row per edge.
private theorem cert_size {k n : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}
    (hn : n ≤ es.length) (hrl : rs.length = es.length)
    (hrb : ∀ t ∈ rs, t.1.1 < n ∧ t.1.2 < n ∧ t.2 < k) :
    (bitEncode rs).length ≤ (bound k).eval (bitEncode (n, es)).length := by
  have hL : es.length ≤ (bitEncode (n, es)).length :=
    (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_snd_le (n, es))
  refine (PolyRaw.length_encode_list_le rs (6 * n + 3 + k) ?_).trans ?_
  · intro t ht
    obtain ⟨h₁, h₂, h₃⟩ := hrb t ht
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    have := bits_le t.1.1
    have := bits_le t.1.2
    have := bits_le t.2
    omega
  · simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_C, hrl]
    exact Nat.mul_le_mul hL (by omega)

/-- **CHROMATIC INDEX of k-regular comparability graphs belongs to NP for every fixed `k ≥ 3`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chromaticIndexRegularComparability_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    chromaticIndexRegularComparabilityDec k ∈ Cslib.Complexity.NP := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (polyCanonical_list (polyCanonical_prod hp polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod hd polyDecodable_nat))
    (P := fun i => WellFormed k i ∧ ChromaticIndexRegularFeasible k i)
    ?_ (polyCheck k) ?_ (bound k) ?_
  · intro x
    cases hx : bitDecode (α := ChromaticIndexRegularInstance) x <;>
      simp [chromaticIndexRegularComparabilityDec, hx]
  · rintro ⟨n, es⟩ rs h
    exact good_sound (of_decide_eq_true h)
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    obtain ⟨rs, hgood, hn, hrl, hrb⟩ := good_complete (by omega) hw hf
    exact ⟨rs, decide_eq_true hgood, cert_size hn hrl hrb⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegularComparability
