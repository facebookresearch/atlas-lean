/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MULTIPLE CHOICE MATCHING belongs to NP

For a decoded instance `(n, E, K)`, `check` tests well-formedness and checks a list of at least
`K` triples from `E`. Their classes must be distinct, and two triples sharing a vertex must be
equal. The selected edges then form a matching with at most one edge per class.

For a well-formed feasible instance, `check_complete` filters `E` to the edges of a witnessing
matching. The resulting list passes `check` and, as a sublist of `E`, has a canonical encoding
no longer than that of the instance. `mem_NP_of_polyRaw` transfers the polynomial-time check on
decoded values to the decision problem on bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Certificate := List (ℕ × ℕ × ℕ)

private def check (i : MultipleChoiceMatchingInstance) (M : Certificate) : Prop :=
  WellFormed i ∧ i.2.2 ≤ M.length ∧ (∀ e ∈ M, e ∈ i.2.1) ∧
    (M.map fun e => e.2.2).Nodup ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ a ∈ [e.1, e.2.1],
      a ∈ [f.1, f.2.1] → e = f

private instance instDecidableCheck (i : MultipleChoiceMatchingInstance) (M : Certificate) :
    Decidable (check i M) := by
  unfold check WellFormed
  infer_instance

private theorem polyCheck :
    PolyRaw fun z : MultipleChoiceMatchingInstance × Certificate => decide (check z.1 z.2) := by
  simp only [check, WellFormed, Bool.decide_and, List.decide_forall_mem]
  simp only [← List.dedup_eq_self, ← not_lt, ne_eq, imp_iff_not_or, Bool.decide_or, decide_not]
  unfold edgeList
  fun_prop

/-- On a well-formed instance, two listed triples with the same endpoints, in either order, are
equal. -/
private theorem eq_of_endpoints {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    {e e' : ℕ × ℕ × ℕ} (he : e ∈ i.2.1) (he' : e' ∈ i.2.1)
    (h : (e.1 = e'.1 ∧ e.2.1 = e'.2.1) ∨ (e.1 = e'.2.1 ∧ e.2.1 = e'.1)) : e = e' := by
  have hp : (e.1, e.2.1) ∈ edgeList i := List.mem_map_of_mem he
  have hp' : (e'.1, e'.2.1) ∈ edgeList i := List.mem_map_of_mem he'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact List.inj_on_of_nodup_map hw.1 he he' (by simp [h₁, h₂])
  · rw [h₁, h₂] at hp
    exact absurd hp (hw.2.1 _ hp').2.2.2

/-- A list passing the check on a decoded instance gives a feasible matching. -/
private theorem check_sound {i : MultipleChoiceMatchingInstance} {M : Certificate}
    (h : check i M) : MultipleChoiceMatchingFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hlen, hedge, hnd, hshare⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hshare
  have hrange : ∀ m ∈ M, m.1 < n ∧ m.2.1 < n ∧ m.1 ≠ m.2.1 := by
    intro m hm
    have hp : (m.1, m.2.1) ∈ edgeList (n, E, K) := List.mem_map_of_mem (hedge m hm)
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.2.1 _ hp
    exact ⟨h₁, h₂, h₃⟩
  -- The subgraph whose edges are those of the triples.
  let S : (Graph (n, E, K)).Subgraph :=
    { verts := {a | ∃ m ∈ M, a.val = m.1 ∨ a.val = m.2.1}
      Adj := fun a b => ∃ m ∈ M,
        (a.val = m.1 ∧ b.val = m.2.1) ∨ (a.val = m.2.1 ∧ b.val = m.1)
      adj_sub := by
        rintro a b ⟨m, hm, h⟩
        have hp : (m.1, m.2.1) ∈ edgeList (n, E, K) := List.mem_map_of_mem (hedge m hm)
        have hne := (hrange m hm).2.2
        change (SimpleGraph.fromRel _).Adj a b
        rw [SimpleGraph.fromRel_adj]
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · refine ⟨fun hab => hne ?_, Or.inl ?_⟩
          · rw [← h₁, ← h₂, hab]
          · rw [h₁, h₂]
            exact hp
        · refine ⟨fun hab => hne ?_, Or.inr ?_⟩
          · rw [← h₁, ← h₂, hab]
          · rw [h₁, h₂]
            exact hp
      edge_vert := by
        rintro a b ⟨m, hm, h | h⟩
        · exact ⟨m, hm, Or.inl h.1⟩
        · exact ⟨m, hm, Or.inr h.1⟩
      symm := ⟨by
        rintro a b ⟨m, hm, h | h⟩
        · exact ⟨m, hm, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨m, hm, Or.inl ⟨h.2, h.1⟩⟩⟩ }
  have hmatch : S.IsMatching := by
    rintro a ⟨m, hm, ha⟩
    have hr := hrange m hm
    have huniq : ∀ b b' : Fin n, S.Adj a b → S.Adj a b' → b = b' := by
      rintro b b' ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩
      have e₁ : m₁ = m₂ := hshare m₁ hm₁ m₂ hm₂ a.val
        (by rcases h₁ with h | h <;> simp [h.1]) (by rcases h₂ with h | h <;> simp [h.1])
      subst e₁
      have hr₁ := (hrange m₁ hm₁).2.2
      apply Fin.ext
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · rw [h₁.2, h₂.2]
      · exact absurd (h₁.1.symm.trans h₂.1) hr₁
      · exact absurd (h₂.1.symm.trans h₁.1) hr₁
      · rw [h₁.2, h₂.2]
    rcases ha with ha | ha
    · exact ⟨⟨m.2.1, hr.2.1⟩, ⟨m, hm, Or.inl ⟨ha, rfl⟩⟩,
        fun b hb => huniq b _ hb ⟨m, hm, Or.inl ⟨ha, rfl⟩⟩⟩
    · exact ⟨⟨m.1, hr.1⟩, ⟨m, hm, Or.inr ⟨ha, rfl⟩⟩,
        fun b hb => huniq b _ hb ⟨m, hm, Or.inr ⟨ha, rfl⟩⟩⟩
  -- The edge set of `S` is in bijection with the triples.
  have himage : Sym2.map Fin.val '' S.edgeSet =
      ↑(M.map fun m => s(m.1, m.2.1)).toFinset := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        obtain ⟨m, hm, h⟩ := (S.mem_edgeSet).mp hy
        refine ⟨m, hm, ?_⟩
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [h₁, h₂]
        · rw [Sym2.map_mk, h₁, h₂]
          exact Sym2.eq_swap
    · rintro ⟨m, hm, rfl⟩
      have hr := hrange m hm
      exact ⟨s(⟨m.1, hr.1⟩, ⟨m.2.1, hr.2.1⟩), (S.mem_edgeSet).mpr ⟨m, hm, Or.inl ⟨rfl, rfl⟩⟩,
        rfl⟩
  have hnodup : (M.map fun m => s(m.1, m.2.1)).Nodup := by
    refine List.Nodup.map_on (fun m hm m' hm' he => ?_) (List.Nodup.of_map _ hnd)
    rcases Sym2.eq_iff.mp he with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hshare m hm m' hm' m.1 (Or.inl rfl) (Or.inl h₁)
    · exact hshare m hm m' hm' m.1 (Or.inl rfl) (Or.inr h₁)
  have hcard : S.edgeSet.ncard = M.length := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), himage,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]
  refine ⟨S, hmatch, hlen.trans_eq hcard.symm, ?_⟩
  rintro e he e' he' hc ⟨hu, hv, m, hm, hme⟩ ⟨hu', hv', m', hm', hme'⟩
  have h₁ : e = m := eq_of_endpoints hw he (hedge m hm) hme
  have h₂ : e' = m' := eq_of_endpoints hw he' (hedge m' hm') hme'
  subst e e'
  exact List.inj_on_of_nodup_map hnd hm hm' hc

/-- For a well-formed feasible instance, some sublist of its edge triples passes the check. -/
private theorem check_complete {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    (hf : MultipleChoiceMatchingFeasible i) :
    ∃ M : Certificate, check i M ∧ M.Sublist i.2.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hS, hK, hcl⟩ := hf
  dsimp only at hK hcl ⊢
  -- The listed edges that lie in the matching.
  let adj : ℕ × ℕ × ℕ → Prop := fun e =>
    ∃ (hu : e.1 < n) (hv : e.2.1 < n), S.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩
  let L := E.filter fun e => decide (adj e)
  have hL : ∀ e ∈ L, e ∈ E ∧ adj e := by
    intro e he
    simpa [L] using he
  have hKL : K ≤ L.length := by
    refine hK.trans ?_
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
    refine (Set.ncard_le_ncard (t := ↑(L.map fun e => s(e.1, e.2.1)).toFinset) ?_).trans ?_
    · rintro z ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        have hab := (S.mem_edgeSet).mp hy
        have hG := S.adj_sub hab
        change (SimpleGraph.fromRel _).Adj a b at hG
        rw [SimpleGraph.fromRel_adj] at hG
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
        rcases hG.2 with h | h
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at hee
          obtain ⟨h₁, h₂⟩ := hee
          have ea : ∀ hu : e.1 < n, (⟨e.1, hu⟩ : Fin n) = a := fun _ => Fin.ext h₁
          have eb : ∀ hv : e.2.1 < n, (⟨e.2.1, hv⟩ : Fin n) = b := fun _ => Fin.ext h₂
          refine ⟨e, ?_, by rw [h₁, h₂]⟩
          simp only [L, List.mem_filter, decide_eq_true_eq]
          exact ⟨he, by rw [h₁]; exact a.isLt, by rw [h₂]; exact b.isLt,
            by rw [ea, eb]; exact hab⟩
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at hee
          obtain ⟨h₁, h₂⟩ := hee
          have eb : ∀ hu : e.1 < n, (⟨e.1, hu⟩ : Fin n) = b := fun _ => Fin.ext h₁
          have ea : ∀ hv : e.2.1 < n, (⟨e.2.1, hv⟩ : Fin n) = a := fun _ => Fin.ext h₂
          refine ⟨e, ?_, by rw [h₁, h₂]; exact Sym2.eq_swap⟩
          simp only [L, List.mem_filter, decide_eq_true_eq]
          exact ⟨he, by rw [h₁]; exact b.isLt, by rw [h₂]; exact a.isLt,
            by rw [ea, eb]; exact hab.symm⟩
    · rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simp)
  refine ⟨L, ⟨hw, hKL, fun e he => (hL e he).1, ?_, ?_⟩, List.filter_sublist⟩
  · refine List.Nodup.map_on (fun e he e' he' hc => ?_)
      (List.Nodup.filter _ (List.Nodup.of_map _ hw.1))
    exact hcl e (hL e he).1 e' (hL e' he').1 hc (hL e he).2 (hL e' he').2
  -- Two listed edges of the matching that share a vertex are equal.
  have huniq : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n),
      S.Adj ⟨a, ha⟩ ⟨b, hb⟩ → S.Adj ⟨a, ha⟩ ⟨c, hc⟩ → b = c := by
    intro a b c ha hb hc h₁ h₂
    exact congrArg Fin.val ((hS (S.edge_vert h₁)).unique h₁ h₂)
  have hmove : ∀ (a a' b : ℕ) (ha : a < n) (ha' : a' < n) (hb : b < n), a = a' →
      S.Adj ⟨a, ha⟩ ⟨b, hb⟩ → S.Adj ⟨a', ha'⟩ ⟨b, hb⟩ := by
    intro a a' b ha ha' hb h hab
    subst h
    exact hab
  intro e he e' he' a ha ha'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ha'
  obtain ⟨heE, hu, hv, hadj⟩ := hL e he
  obtain ⟨heE', hu', hv', hadj'⟩ := hL e' he'
  apply eq_of_endpoints hw heE heE'
  rcases ha with rfl | rfl <;> rcases ha' with h | h
  · exact Or.inl ⟨h, huniq _ _ _ hu hv hv' hadj (hmove _ _ _ hu' hu hv' h.symm hadj')⟩
  · exact Or.inr ⟨h, huniq _ _ _ hu hv hu' hadj (hmove _ _ _ hv' hu hu' h.symm hadj'.symm)⟩
  · exact Or.inr ⟨huniq _ _ _ hv hu hv' hadj.symm (hmove _ _ _ hu' hv hv' h.symm hadj'), h⟩
  · exact Or.inl ⟨huniq _ _ _ hv hu hu' hadj.symm
      (hmove _ _ _ hv' hv hu' h.symm hadj'.symm), h⟩

/-- **MULTIPLE CHOICE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipleChoiceMatching_mem_NP :
    multipleChoiceMatchingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cm := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have dm := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cm cn))
    (polyDecodable_prod dn (polyDecodable_prod dm dn)) cm dm
    (P := fun i => WellFormed i ∧ MultipleChoiceMatchingFeasible i)
    (fun x => ?_) polyCheck (fun i M h => ?_) Polynomial.X (fun i hi => ?_)
  · unfold multipleChoiceMatchingDec
    cases bitDecode (α := MultipleChoiceMatchingInstance) x <;> simp
  · have hc : check i M := of_decide_eq_true h
    exact ⟨hc.1, check_sound hc⟩
  · obtain ⟨M, hc, hsub⟩ := check_complete hi.1 hi.2
    refine ⟨M, decide_eq_true hc, (length_bitEncode_sublist hsub).trans ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod i, length_bitEncode_prod i.2]
    omega

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching
