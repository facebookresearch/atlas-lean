/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# BOUNDED COMPONENT SPANNING FOREST belongs to NP

A certificate lists rows `(v, j, d, a, b)` with a vertex, a block label, a depth and two
endpoints. Within a block, vertices occupy ordered intervals `[a, b)` of length their weight
inside `[0, B)`. Depth decreases along some edge within the block at every nonzero depth,
and at most one vertex has depth zero. Conversely, distances from a root and partial sums of
weights in vertex order give such rows. Only the labels actually used count as blocks.

The verifier is a Boolean test on the decoded instance and rows. It checks that the instance is
well-formed, that the rows meet the conditions above, that some row has vertex zero, and that the
vertex of each row is `n - 1` or has its successor in another row. All loops run over the lists of
the instance and the certificate; none counts up to an arbitrary binary input. A well-formed
instance has one weight per vertex, which bounds `n` by the length of its canonical encoding, so a
yes-instance has an accepted certificate of polynomial length.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def Compatible (e f : Row) : Prop :=
  (e.1 = f.1 → e.2.1 = f.2.1 ∧ e.2.2.1 = f.2.2.1) ∧
  (e.2.1 = f.2.1 → (e.2.2.1 = 0 → f.2.2.1 = 0 → e.1 = f.1) ∧
    (e.1 < f.1 → e.2.2.2.2 ≤ f.2.2.2.1))

private def Closer (E : List (ℕ × ℕ)) (e f : Row) : Prop :=
  e.2.1 = f.2.1 ∧ f.2.2.1 < e.2.2.1 ∧ ((e.1, f.1) ∈ E ∨ (f.1, e.1) ∈ E)

private def Valid (i : BoundedComponentSpanningForestInstance) (C : List Row) : Prop :=
  (∃ e ∈ C, e.1 = 0) ∧ ∀ e ∈ C,
    e.1 < i.1 ∧ e.2.1 < i.2.2.2.1 ∧
    e.2.2.2.1 + i.2.2.1.getD e.1 0 = e.2.2.2.2 ∧ e.2.2.2.2 ≤ i.2.2.2.2 ∧
    (e.1 + 1 = i.1 ∨ ∃ f ∈ C, e.1 + 1 = f.1) ∧
    (∀ f ∈ C, Compatible e f) ∧ (e.2.2.1 = 0 ∨ ∃ f ∈ C, Closer i.2.1 e f)

/-! ### Soundness -/

private theorem connected_of_depth {V : Type} (G : SimpleGraph V) (d : V → ℕ)
    (hne : Nonempty V) (hu : ∀ u v, d u = 0 → d v = 0 → u = v)
    (hp : ∀ u, d u = 0 ∨ ∃ v, G.Adj u v ∧ d v < d u) : G.Connected := by
  have reach : ∀ u, ∃ r, d r = 0 ∧ G.Reachable u r := by
    intro u
    induction hd : d u using Nat.strong_induction_on generalizing u with
    | _ _ ih =>
      rcases hp u with h | ⟨v, hv, hl⟩
      · exact ⟨u, h, .refl _⟩
      obtain ⟨r, hr, hvr⟩ := ih (d v) (hl.trans_eq hd) v rfl
      exact ⟨r, hr, hv.reachable.trans hvr⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, hne⟩
  obtain ⟨r, hr, hur⟩ := reach u
  obtain ⟨s, hs, hvs⟩ := reach v
  rw [hu r s hr hs] at hur
  exact hur.trans hvs.symm

-- Removing the largest vertex leaves all earlier intervals below its left endpoint.
private theorem sum_le_of_order {n B : ℕ} (w a : Fin n → ℕ) (S : Finset (Fin n))
    (hend : ∀ v ∈ S, a v + w v ≤ B)
    (hord : ∀ u ∈ S, ∀ v ∈ S, u < v → a u + w u ≤ a v) : ∑ v ∈ S, w v ≤ B := by
  induction S using Finset.induction_on_max generalizing B with
  | empty => simp
  | insert v S hlt ih =>
    have hv : v ∉ S := fun h => (hlt v h).false
    have hsub := Finset.subset_insert v S
    have h := ih (B := a v) (fun u hu => hord u (hsub hu) v (Finset.mem_insert_self ..) (hlt u hu))
      (fun u hu t ht => hord u (hsub hu) t (hsub ht))
    rw [Finset.sum_insert hv, add_comm]
    exact (Nat.add_le_add_right h _).trans (hend v (Finset.mem_insert_self ..))

private theorem sound {i : BoundedComponentSpanningForestInstance} {C : List Row}
    (h : Valid i C) : BoundedComponentSpanningForestFeasible i := by
  classical
  have cover : ∀ m, m < i.1 → ∃ e ∈ C, e.1 = m := by
    intro m hm
    induction m with
    | zero => exact h.1
    | succ m ih =>
      obtain ⟨e, he, hv⟩ := ih (by omega)
      rcases (h.2 e he).2.2.2.2.1 with hlast | ⟨f, hf, hs⟩
      · omega
      exact ⟨f, hf, by omega⟩
  -- Repeated rows for a vertex must agree on label and depth, so any representative works.
  choose r hr hv using fun v : Fin i.1 => cover v.val v.isLt
  have ok (v : Fin i.1) := h.2 (r v) (hr v)
  let label : Fin i.1 → Fin i.2.2.2.1 := fun v => ⟨(r v).2.1, (ok v).2.1⟩
  let eqv := Fintype.equivFin (Set.range label)
  let c := eqv ∘ Set.rangeFactorization label
  have hc : Function.Surjective c := eqv.surjective.comp Set.rangeFactorization_surjective
  have same (u v) : c u = c v ↔ (r u).2.1 = (r v).2.1 := by
    simp only [c, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq,
      Set.rangeFactorization_eq_rangeFactorization_iff, label, Fin.mk.injEq]
  have pair (u v) := (ok u).2.2.2.2.2.1 (r v) (hr v)
  have hle : Fintype.card (Set.range label) ≤ i.2.2.2.1 :=
    (Fintype.card_le_of_injective (fun z : Set.range label => z.val)
      Subtype.val_injective).trans (Fintype.card_fin _).le
  refine ⟨_, hle, c, hc, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hvj⟩ := hc j
    refine connected_of_depth _ (fun u => (r u.val).2.2.1) ⟨⟨v, hvj⟩⟩ ?_ ?_
    · rintro ⟨u, hu⟩ ⟨t, ht⟩ du dt
      have he := ((pair u t).2 ((same u t).mp (Eq.trans hu (Eq.symm ht)))).1 du dt
      exact Subtype.ext (Fin.ext ((hv u).symm.trans (he.trans (hv t))))
    · rintro ⟨u, hu⟩
      rcases (ok u).2.2.2.2.2.2 with hz | ⟨f, hf, heq, hd, hedge⟩
      · exact Or.inl hz
      let t : Fin i.1 := ⟨f.1, (h.2 f hf).1⟩
      obtain ⟨hj, hd'⟩ := ((ok t).2.2.2.2.2.1 f hf).1 (hv t)
      have hut := (same u t).mpr (heq.trans hj.symm)
      have hlt := hd'.trans_lt hd
      refine Or.inr ⟨⟨t, hut.symm.trans hu⟩, ?_, hlt⟩
      change u ≠ t ∧ ((u.val, t.val) ∈ i.2.1 ∨ (t.val, u.val) ∈ i.2.1)
      rw [hv u] at hedge
      exact ⟨fun he => (ne_of_lt hlt) (congrArg (fun z => (r z).2.2.1) he.symm), hedge⟩
  · have hadd (v : Fin i.1) : (r v).2.2.2.1 + i.2.2.1.getD v.val 0 = (r v).2.2.2.2 := by
      rw [← hv v]; exact (ok v).2.2.1
    apply sum_le_of_order _ (fun v => (r v).2.2.2.1)
    · intro v _
      rw [hadd]
      exact (ok v).2.2.2.1
    · intro u hu v hver hlt
      have he := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hver).2.symm
      rw [hadd]
      apply ((pair u v).2 ((same u v).mp he)).2
      rw [hv, hv]
      exact hlt

/-! ### Constructing a certificate -/

private theorem depths {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (hc : ∀ j, (G.induce {v | c v = j}).Connected) :
    ∃ d : Fin n → ℕ, (∀ v, d v < n) ∧
      (∀ u v, c u = c v → d u = 0 → d v = 0 → u = v) ∧
      ∀ v, d v = 0 ∨ ∃ u, c v = c u ∧ d u < d v ∧ G.Adj v u := by
  classical
  let S (j : Fin k) := {v | c v = j}
  let root (j : Fin k) : S j := Classical.choice (hc j).nonempty
  let D (j : Fin k) (v : S j) := (G.induce (S j)).dist (root j) v
  let d (v : Fin n) := D (c v) ⟨v, rfl⟩
  have eq (j) (v : S j) : d v.val = D j v := by
    rcases v with ⟨v, hv⟩
    change c v = j at hv
    subst j
    rfl
  refine ⟨d, fun v => ?_, fun u v huv hu hv => ?_, fun v => ?_⟩
  · obtain ⟨p, hp, hl⟩ := ((hc (c v)).preconnected (root (c v)) ⟨v, rfl⟩).exists_path_of_dist
    have hcard := Fintype.card_le_of_injective (fun u : S (c v) => u.val) Subtype.val_injective
    exact hl.symm.trans_lt (hp.length_lt.trans_le (hcard.trans (Fintype.card_fin n).le))
  · have hu' : D (c v) ⟨u, huv⟩ = 0 := (eq (c v) ⟨u, huv⟩).symm.trans hu
    have h₁ := (hc (c v)).dist_eq_zero_iff.mp hu'
    have h₂ := (hc (c v)).dist_eq_zero_iff.mp (show D (c v) ⟨v, rfl⟩ = 0 from hv)
    exact congrArg Subtype.val (h₁.symm.trans h₂)
  · by_cases h : (⟨v, rfl⟩ : S (c v)) = root (c v)
    · exact Or.inl ((hc (c v)).dist_eq_zero_iff.mpr h.symm)
    obtain ⟨u, ha, hd⟩ := SimpleGraph.exists_parent (hc (c v)) h
    refine Or.inr ⟨u.val, Eq.symm u.property, ?_, SimpleGraph.induce_adj.mp ha⟩
    rw [eq (c v) u]
    exact Nat.lt_of_succ_le hd.le

private theorem complete {i : BoundedComponentSpanningForestInstance} (hw : WellFormed i)
    (hf : BoundedComponentSpanningForestFeasible i) :
    ∃ C, Valid i C ∧ C.length = i.1 ∧ ∀ e ∈ C, e.2.2.1 < i.1 := by
  obtain ⟨k, hk, c, -, hc⟩ := hf
  obtain ⟨d, hd, hu, hp⟩ := depths (Graph i) c fun j => (hc j).1
  let w (v : Fin i.1) := i.2.2.1.getD v.val 0
  let before (v : Fin i.1) := Finset.univ.filter fun u => c u = c v ∧ u < v
  let a (v : Fin i.1) := ∑ u ∈ before v, w u
  have fit (v : Fin i.1) (T : Finset (Fin i.1)) (hv : v ∈ T) (hs : before v ⊆ T) :
      a v + w v ≤ ∑ t ∈ T, w t := by
    have hn : v ∉ before v := by simp [before]
    unfold a
    rw [add_comm, ← Finset.sum_insert hn]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset hv hs)
  let r (v : Fin i.1) : Row := (v.val, (c v).val, d v, a v, a v + w v)
  have mem (v) : r v ∈ List.ofFn r := List.mem_ofFn.mpr ⟨v, rfl⟩
  have hn := hw.2.2.1.trans_le hw.2.2.2.1
  refine ⟨List.ofFn r, ⟨⟨_, mem ⟨0, hn⟩, rfl⟩, ?_⟩, List.length_ofFn, ?_⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    refine ⟨v.isLt, (c v).isLt.trans_le hk, rfl, ?_, ?_, ?_, ?_⟩
    · refine (fit v (Finset.univ.filter fun u => c u = c v)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) ?_).trans (hc (c v)).2
      intro u h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
    · rcases (Nat.succ_le_of_lt v.isLt).eq_or_lt with h | h
      · exact Or.inl h
      exact Or.inr ⟨_, mem ⟨v.val + 1, h⟩, rfl⟩
    · intro f hf
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf
      refine ⟨fun h => ?_, fun h => ⟨fun h₁ h₂ => ?_, fun hlt => ?_⟩⟩
      · have : v = u := Fin.ext h
        rw [this]; exact ⟨rfl, rfl⟩
      · exact congrArg Fin.val (hu v u (Fin.ext h) h₁ h₂)
      · have he : c v = c u := Fin.ext h
        refine fit v (before u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hlt⟩) ?_
        intro t ht
        obtain ⟨ht', htv, hlt'⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨ht', htv.trans he, hlt'.trans hlt⟩
    · rcases hp v with hz | ⟨u, he, hl, ha⟩
      · exact Or.inl hz
      exact Or.inr ⟨_, mem u, congrArg Fin.val he, hl, ha.2⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp he
    exact hd v

/-! ### Certificate size and polynomial-time verification -/

private theorem short {i : BoundedComponentSpanningForestInstance} {C : List Row}
    (hw : WellFormed i) (h : Valid i C) (hl : C.length = i.1) (hd : ∀ e ∈ C, e.2.2.1 < i.1) :
    (bitEncode C).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  have hL : i.2.2.1.length ≤ (bitEncode i).length ∧ i.2.2.2.2.size ≤ (bitEncode i).length := by
    have := length_le_length_bitEncode i.2.2.1
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  generalize (bitEncode i).length = L at hL ⊢
  obtain ⟨-, hn, -, hK, -⟩ := hw
  have hs := size_le_self i.1
  refine (length_bitEncode_list_le (m := 9 * L + 4) fun e he => ?_).trans
    (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨hv, hj, ha, hb, -⟩ := h.2 e he
  have hv' := Nat.size_le_size hv.le
  have hj' := Nat.size_le_size (hj.le.trans hK)
  have hd' := Nat.size_le_size (hd e he).le
  have ha' := Nat.size_le_size ((Nat.le_add_right _ _).trans (ha.trans_le hb))
  have hb' := Nat.size_le_size hb
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

open Classical in
private theorem polyCheck : PolyRaw fun z : BoundedComponentSpanningForestInstance × List Row =>
    decide (WellFormed z.1 ∧ Valid z.1 z.2) := by
  simp only [WellFormed, Valid, Compatible, Closer, ne_eq, ← List.dedup_eq_self, ← Nat.not_lt,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  -- Expand the implications only after converting the bounded quantifiers.
  simp only [Decidable.imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **BOUNDED COMPONENT SPANNING FOREST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedComponentSpanningForest_mem_NP :
    boundedComponentSpanningForestDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ BoundedComponentSpanningForestFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp)
      (polyCanonical_prod (polyCanonical_list cn) cp)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp)
      (polyDecodable_prod (polyDecodable_list dn) dp)))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cp))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dp))))
    (fun x => ?_) polyCheck (fun i C h => (of_decide_eq_true h).imp_right sound)
    (Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9)) ?_
  · unfold boundedComponentSpanningForestDec
    cases bitDecode (α := BoundedComponentSpanningForestInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, h, hl, hd⟩ := complete hw hf
    exact ⟨C, decide_eq_true ⟨hw, h⟩, by simpa using short hw h hl hd⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
