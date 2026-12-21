/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FaultDetectionDirectedGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.WellFoundedSet
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Fault detection in directed graphs belongs to NP

The binary vertex count can be much larger than the arc list. A certificate lists only a
support `V` containing both ends of every arc, a table `R` of positive reachability and tests
`T` covering `V`. Outside the support, each isolated vertex requires its own diagonal test.
Three binary counters give the support size, the number of omitted vertices and the remaining
test budget. This avoids enumerating the omitted vertices even when checking the budget.

The table contains every arc, is closed under extending by one arc and has no diagonal entry.
These conditions certify acyclicity. Conversely every entry must split off a last arc, so
well-founded induction in the certified DAG rules out spurious reachability.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Relation
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Cert := List ℕ × Pairs × Pairs × ℕ × ℕ × ℕ
private abbrev Input := FaultDetectionDirectedGraphsInstance × Cert

private def Table (E R : Pairs) : Prop :=
  (∀ e ∈ E, e ∈ R) ∧
  ∀ p ∈ R, p.1 ≠ p.2 ∧
    (∀ e ∈ E, p.2 = e.1 → (p.1, e.2) ∈ R) ∧
    ∃ e ∈ E, e.2 = p.2 ∧ (p.1 = e.1 ∨ (p.1, e.1) ∈ R)

private def Pass (i : FaultDetectionDirectedGraphsInstance) (c : Cert) : Prop :=
  let (n, E, K) := i
  let (V, R, T, m, d, b) := c
  0 < K ∧ E.Nodup ∧ V.Nodup ∧ V.length = m ∧ m + d = n ∧ d + b = K ∧ T.length ≤ b ∧
  (∀ v ∈ V, v < n) ∧ (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) ∧ Table E R ∧
  (∀ p ∈ T, p.1 < n ∧ p.2 < n ∧ ∀ e ∈ E, e.2 ≠ p.1 ∧ e.1 ≠ p.2) ∧
  ∀ v ∈ V, ∃ p ∈ T, (p.1 = v ∨ (p.1, v) ∈ R) ∧ (v = p.2 ∨ (v, p.2) ∈ R)

/-! ### Soundness -/

private theorem table_correct {i : FaultDetectionDirectedGraphsInstance} {R : Pairs}
    (he : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (hr : Table i.2.1 R) :
    (∀ v, ¬ TransGen (Graph i).Adj v v) ∧
    ∀ u v : Fin i.1, (u.val = v.val ∨ (u.val, v.val) ∈ R) → ReflTransGen (Graph i).Adj u v := by
  have sub {u v} (h : TransGen (Graph i).Adj u v) : (u.val, v.val) ∈ R := by
    induction h with
    | single h => exact hr.1 _ h
    | @tail y z _ hy ih => exact (hr.2 _ ih).2.1 (y.val, z.val) hy rfl
  have ac : ∀ v, ¬ TransGen (Graph i).Adj v v := fun _ h => (hr.2 _ (sub h)).1 rfl
  have : IsStrictOrder _ (TransGen (Graph i).Adj) :=
    { irrefl := ac, trans := fun _ _ _ => TransGen.trans }
  have wf : WellFounded (TransGen (Graph i).Adj) :=
    Set.wellFoundedOn_univ.mp (Set.finite_univ.wellFoundedOn)
  refine ⟨ac, fun u v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    rintro (h | h)
    · exact (Fin.ext h : u = v) ▸ ReflTransGen.refl
    obtain ⟨e, ha, hv, hprev⟩ := (hr.2 _ h).2.2
    let w : Fin i.1 := ⟨e.1, (he e ha).1⟩
    have hw : (Graph i).Adj w v := by
      change (e.1, v.val) ∈ i.2.1
      change e.2 = v.val at hv
      rwa [← hv, Prod.mk.eta]
    exact .tail (ih w (.single hw) hprev) hw

private def lower {n : ℕ} (p : Fin n × Fin n) := (p.1.val, p.2.val)

private theorem lower_injective {n : ℕ} : Function.Injective (lower (n := n)) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem sound {i : FaultDetectionDirectedGraphsInstance} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ FaultDetectionDirectedGraphsFeasible i := by
  classical
  obtain ⟨V, R, T, m, d, b⟩ := c
  simp only [Pass] at h
  obtain ⟨hk, hn, hv, hm, hd, hb, ht, hvn, he, hr, hp, hc⟩ := h
  have he' : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 := fun e ha =>
    ⟨hvn _ (he e ha).1, hvn _ (he e ha).2⟩
  obtain ⟨ac, reach⟩ := table_correct (i := i) he' hr
  let S := Finset.univ.filter (fun v : Fin i.1 => v.val ∈ V)
  let U := Finset.univ.filter (fun p : Fin i.1 × Fin i.1 => lower p ∈ T)
  let diag := fun v : Fin i.1 => (v, v)
  have hs : S.image Fin.val = V.toFinset := by
    ext v
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun h => ⟨⟨v, hvn v h⟩, h, rfl⟩⟩
  have hs' := congrArg Finset.card hs
  rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hv] at hs'
  have hu : U.card ≤ T.length := by
    rw [← Finset.card_image_of_injective U lower_injective]
    refine (Finset.card_le_card ?_).trans T.toFinset_card_le
    intro q hq
    obtain ⟨p, hmem, rfl⟩ := Finset.mem_image.mp hq
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hmem).2
  refine ⟨⟨hn, he', ac, hk⟩, U ∪ Sᶜ.image diag, ?_, ?_, ?_⟩
  · have hsum := S.card_compl_add_card
    rw [Fintype.card_fin] at hsum
    change m + d = i.1 at hd
    change d + b = i.2.2 at hb
    have hd' : Sᶜ.card = d := by omega
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hu Finset.card_image_le).trans
      (by rw [hd', ← hb, Nat.add_comm]; exact Nat.add_le_add_left ht _))
  · intro p hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · have hio := (hp _ (Finset.mem_filter.mp hmem).2).2.2
      exact ⟨fun u hu => (hio (u.val, p.1.val) hu).1 rfl,
        fun u hu => (hio (p.2.val, u.val) hu).2 rfl⟩
    · obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.mp hmem
      have hnot : v.val ∉ V := by simpa [S] using hvc
      exact ⟨fun u hh => hnot (he (u.val, v.val) hh).2,
        fun u hh => hnot (he (v.val, u.val) hh).1⟩
  · intro v
    by_cases hmem : v.val ∈ V
    · obtain ⟨p, hpt, h₁, h₂⟩ := hc _ hmem
      obtain ⟨h₃, h₄, -⟩ := hp p hpt
      exact ⟨(⟨p.1, h₃⟩, ⟨p.2, h₄⟩), Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩), reach _ _ h₁, reach _ _ h₂⟩
    · exact ⟨diag v, Finset.mem_union_right _ (Finset.mem_image_of_mem diag
        (show v ∈ Sᶜ by simp [S, hmem])), .refl, .refl⟩

/-! ### Constructing a small certificate -/

private def Short (i : FaultDetectionDirectedGraphsInstance) (c : Cert) : Prop :=
  c.1.length ≤ 2 * i.2.1.length ∧
  c.2.1.length ≤ (2 * i.2.1.length) ^ 2 ∧ c.2.2.1.length ≤ (2 * i.2.1.length) ^ 2 ∧
  ∀ p ∈ c.2.1, p.1 < i.1 ∧ p.2 < i.1

private theorem complete {i : FaultDetectionDirectedGraphsInstance} (hw : WellFormed i)
    (hf : FaultDetectionDirectedGraphsFeasible i) : ∃ c, Pass i c ∧ Short i c := by
  classical
  obtain ⟨hn, he, hac, hk⟩ := hw
  obtain ⟨T, ht, hio, hc⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let S := Finset.univ.filter (fun v : Fin i.1 => v.val ∈ ends)
  have hs {u v} (ha : (Graph i).Adj u v) : u ∈ S ∧ v ∈ S := by
    change (u.val, v.val) ∈ i.2.1 at ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ends, List.mem_append]
    exact ⟨Or.inl (List.mem_map_of_mem (f := Prod.fst) ha),
      Or.inr (List.mem_map_of_mem (f := Prod.snd) ha)⟩
  have sizeS : S.card ≤ 2 * i.2.1.length := by
    have sub : S.image Fin.val ⊆ ends.toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have := (Finset.card_le_card sub).trans ends.toFinset_card_le
    simpa [Finset.card_image_of_injective _ Fin.val_injective, ends, two_mul] using this
  let U := T ∩ (S ×ˢ S)
  -- The complement accounts for one distinct, compulsory test per vertex.
  let D := Sᶜ.image (fun v => (v, v))
  have hd : D ⊆ T := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨x, y⟩, hxy, hx, hy⟩ := hc v
    have hnot := Finset.mem_compl.mp hv
    rcases hx.cases_tail with h | ⟨_, _, ha⟩
    · rcases hy.cases_head with h' | ⟨_, ha, _⟩
      · change v = x at h
        change v = y at h'
        rwa [← h, ← h'] at hxy
      · exact (hnot (hs ha).1).elim
    · exact (hnot (hs ha).2).elim
  have budget : U.card + Sᶜ.card ≤ i.2.2 := by
    have dis : Disjoint U D := by
      refine Finset.disjoint_left.mpr fun p hu hD => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hD
      exact Finset.mem_compl.mp hv (Finset.mem_product.mp (Finset.mem_inter.mp hu).2).1
    have sub : U ∪ D ⊆ T := Finset.union_subset Finset.inter_subset_left hd
    have h := (Finset.card_le_card sub).trans ht
    rw [Finset.card_union_of_disjoint dis, show D.card = Sᶜ.card from
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)] at h
    exact h
  let R := (S ×ˢ S).filter fun p => TransGen (Graph i).Adj p.1 p.2
  let rs := (R.image lower).toList
  have put {u v} (h : TransGen (Graph i).Adj u v) : (u.val, v.val) ∈ rs := by
    obtain ⟨_, ha, -⟩ := TransGen.head'_iff.mp h
    obtain ⟨_, -, hb⟩ := TransGen.tail'_iff.mp h
    have hp : (u, v) ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(hs ha).1, (hs hb).2⟩, h⟩
    exact Finset.mem_toList.mpr (Finset.mem_image_of_mem lower hp)
  have put' {u v} (h : ReflTransGen (Graph i).Adj u v) :
      u.val = v.val ∨ (u.val, v.val) ∈ rs := by
    rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (put h)
  have tab : Table i.2.1 rs := by
    constructor
    · intro e ha
      exact put (u := ⟨e.1, (he e ha).1⟩) (v := ⟨e.2, (he e ha).2⟩) (.single ha)
    intro p hp
    obtain ⟨⟨u, v⟩, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hp)
    have h : TransGen (Graph i).Adj u v := (Finset.mem_filter.mp hm).2
    refine ⟨fun huv => hac u (by rwa [← (Fin.ext huv : u = v)] at h), ?_, ?_⟩
    · intro e ha hy
      apply put (v := ⟨e.2, (he e ha).2⟩) (u := u)
      apply h.tail
      change v.val = e.1 at hy
      change (v.val, e.2) ∈ i.2.1
      rwa [hy, Prod.mk.eta]
    · obtain ⟨w, hw, ha⟩ := TransGen.tail'_iff.mp h
      exact ⟨(w.val, v.val), ha, rfl, put' hw⟩
  let V := (S.image Fin.val).toList
  let ts := (U.image lower).toList
  have lenV : V.length = S.card := by
    rw [show V = (S.image Fin.val).toList from rfl, Finset.length_toList,
      Finset.card_image_of_injective _ Fin.val_injective]
  have small {A : Finset (Fin i.1 × Fin i.1)} (ha : A ⊆ S ×ˢ S) :
      (A.image lower).toList.length ≤ (2 * i.2.1.length) ^ 2 := by
    rw [Finset.length_toList, sq]
    apply Finset.card_image_le.trans ((Finset.card_le_card ha).trans ?_)
    rw [Finset.card_product]
    exact Nat.mul_le_mul sizeS sizeS
  refine ⟨(V, rs, ts, S.card, Sᶜ.card, i.2.2 - Sᶜ.card), ?_,
    lenV.le.trans sizeS, small (Finset.filter_subset _ _), small Finset.inter_subset_right, ?_⟩
  · refine ⟨hk, hn, Finset.nodup_toList _, lenV, ?_, ?_, ?_, ?_, ?_, tab, ?_, ?_⟩
    · simp
    · exact Nat.add_sub_of_le (by omega)
    · exact (Finset.length_toList _).le.trans (Finset.card_image_le.trans (by omega))
    · intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hx)
      exact v.isLt
    · intro e ha
      obtain ⟨hu, hv⟩ := hs (u := ⟨e.1, (he e ha).1⟩) (v := ⟨e.2, (he e ha).2⟩) ha
      exact ⟨Finset.mem_toList.mpr (Finset.mem_image_of_mem Fin.val hu),
        Finset.mem_toList.mpr (Finset.mem_image_of_mem Fin.val hv)⟩
    · intro p hp
      obtain ⟨⟨u, v⟩, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hp)
      obtain ⟨hu, hv⟩ := hio _ (Finset.mem_inter.mp hm).1
      refine ⟨u.isLt, v.isLt, fun e ha => ⟨fun h => hu ⟨e.1, (he e ha).1⟩ ?_,
        fun h => hv ⟨e.2, (he e ha).2⟩ ?_⟩⟩
      · change (e.1, u.val) ∈ i.2.1
        change e.2 = u.val at h
        rwa [← h, Prod.mk.eta]
      · change (v.val, e.2) ∈ i.2.1
        change e.1 = v.val at h
        rwa [← h, Prod.mk.eta]
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hx)
      obtain ⟨p, hp, h₁, h₂⟩ := hc v
      have hu : p ∈ U := by
        refine Finset.mem_inter.mpr ⟨hp, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · rcases h₁.cases_head with h | ⟨_, ha, -⟩
          · exact h.symm ▸ hv
          · exact (hs ha).1
        · rcases h₂.cases_tail with h | ⟨_, -, ha⟩
          · exact h.symm ▸ hv
          · exact (hs ha).2
      exact ⟨lower p, Finset.mem_toList.mpr (Finset.mem_image_of_mem lower hu), put' h₁, put' h₂⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hp)
    exact ⟨q.1.isLt, q.2.isLt⟩

/-! ### Computing predicates on decoded data

`Reads` and `Tests` keep the raw polynomial-time map together with its specification on every
successful decoding, not just on the canonical encoding. The list quantifier passes the enclosing
input to the body as the first field of a pair.
-/

section Decoded

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → (g s = true ↔ P a)

private theorem decodePack {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, hx, hy]

private theorem Reads.self : Reads (fun a : α => a) :=
  ⟨fun s => s, polyDecode polyEncode, fun h => h⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun ha => (decode_pair_fields (h ha)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun ha => (decode_pair_fields (h ha)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads (fun a : α × γ => f a.1) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun ha => h (decode_pair_fields ha).1⟩

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨_, hf, h⟩ := hf
  obtain ⟨_, hg, k⟩ := hg
  exact ⟨_, polyPack hf hg, fun ha => decodePack (h ha) (k ha)⟩

private theorem Tests.pre {P : β → Prop} (h : Tests P) {f : α → β} (hf : Reads f) :
    Tests (fun a => P (f a)) := by
  obtain ⟨_, hg, h⟩ := h
  obtain ⟨_, hf, k⟩ := hf
  exact ⟨_, hf.comp hg, fun ha => h (k ha)⟩

variable {P Q : α → Prop}

private theorem Tests.both (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun ha => by simp only [Bool.and_eq_true, h ha, k ha]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨_, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun ha => by simp [← h ha]⟩

private theorem Tests.alt (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun ha => by simp only [Bool.or_eq_true, h ha, k ha]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Reads.every {l : α → List β} (hl : Reads l) {p : α × β → Prop}
    (hp : Tests p) : Tests (fun a => ∀ b ∈ l a, p (a, b)) := by
  classical
  obtain ⟨g, hg, h⟩ := hl
  obtain ⟨f, hf, k⟩ := hp
  let run := fun x y => f (delimit x ++ y)
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := run) ((polyPack polyFirstFrame polyAfterFrame).comp hf) hid hg,
    fun {s a} ha => ?_⟩
  have eq := allF_decode (P := run) (Q := fun b => decide (p (a, b))) (c := s) (h ha)
    (fun _ _ hb => Bool.eq_iff_iff.mpr ((k (decodePack ha hb)).trans decide_eq_true_iff.symm))
  simp only [eq, List.all_eq_true, decide_eq_true_eq]

private theorem Reads.someOf {l : α → List β} (hl : Reads l) {p : α × β → Prop}
    (hp : Tests p) : Tests (fun a => ∃ b ∈ l a, p (a, b)) := by
  simpa only [not_forall, exists_prop, not_not] using (hl.every hp.neg).neg

private theorem Reads.eqNat {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨_, hf, h⟩ := hf
  obtain ⟨_, hg, k⟩ := hg
  exact ⟨_, polyNatEq hf hg, fun ha => by rw [decide_eq_true_eq, Option.some.inj (h ha),
    Option.some.inj (k ha)]⟩

private theorem Reads.ltNat {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨_, hf, h⟩ := hf
  obtain ⟨_, hg, k⟩ := hg
  exact ⟨_, polyNatLt hf hg, fun ha => by rw [decide_eq_true_eq, Option.some.inj (h ha),
    Option.some.inj (k ha)]⟩

private theorem Reads.sum {f g z : α → ℕ} (hf : Reads f) (hg : Reads g) (hz : Reads z) :
    Tests (fun a => f a + g a = z a) := by
  obtain ⟨_, hf, h⟩ := hf
  obtain ⟨_, hg, k⟩ := hg
  obtain ⟨_, hz, j⟩ := hz
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hf hg hz, fun ha => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h ha), Option.some.inj (k ha), Option.some.inj (j ha)]

private theorem Reads.count {l : α → List β} {f : α → ℕ} (hl : Reads l) (hf : Reads f) :
    Tests (fun a => (l a).length = f a) := by
  obtain ⟨_, hl, h⟩ := hl
  obtain ⟨_, hf, k⟩ := hf
  exact ⟨_, polyFrameCountEq hf hl, fun ha => by
    rw [frameCountEq_decode (h ha), Option.some.inj (k ha), decide_eq_true_eq]⟩

private theorem Reads.atMost {l : α → List β} {f : α → ℕ} (hl : Reads l) (hf : Reads f) :
    Tests (fun a => (l a).length ≤ f a) := by
  obtain ⟨_, hl, h⟩ := hl
  obtain ⟨_, hf, k⟩ := hf
  exact ⟨_, polyNotB (polyFrameLt hf hl), fun ha => by
    simp [frameLt_decode (h ha), Option.some.inj (k ha)]⟩

private theorem natMember : Tests (fun q : ℕ × List ℕ => q.1 ∈ q.2) := by
  have q := Reads.self (α := ℕ × List ℕ)
  have z := Reads.self (α := (ℕ × List ℕ) × ℕ)
  simpa only [exists_eq_right] using q.snd.someOf (z.snd.eqNat z.fst.fst)

private theorem pairMember : Tests (fun q : (ℕ × ℕ) × Pairs => q.1 ∈ q.2) := by
  have q := Reads.self (α := (ℕ × ℕ) × Pairs)
  have z := Reads.self (α := ((ℕ × ℕ) × Pairs) × (ℕ × ℕ))
  have eq : Tests (fun a : ((ℕ × ℕ) × Pairs) × (ℕ × ℕ) => a.2 = a.1.1) := by
    simpa only [Prod.ext_iff] using (z.snd.fst.eqNat z.fst.fst.fst).both
      (z.snd.snd.eqNat z.fst.fst.snd)
  simpa only [exists_eq_right] using q.snd.someOf eq

/-- A nonempty encoded list is also a pair of its head and its tail. Drop the head exactly
when it is fresh; a duplicate stops the iteration with a nonempty suffix. -/
private theorem distinctTest (hm : Tests (fun q : α × List α => q.1 ∈ q.2)) :
    Tests (fun l : List α => l.Nodup) := by
  obtain ⟨f, hf, hmem⟩ := hm
  let step := fun s => if f s then s else afterFrame s
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hstep : IsPolyTime step := polyIte hf hid polyAfterFrame
  have hit := IsPolyTime.iterate hstep 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s
    unfold step
    split <;> omega)
  refine ⟨_, hit.comp polyIsEmpty, fun {s l} hs => ?_⟩
  have run (xs : List α) (x : Bits) (hx : bitDecode x = some xs) (k : ℕ) (hk : xs.length ≤ k) :
      step^[k] x = [] ↔ xs.Nodup := by
    obtain ⟨bs, rfl, hbs⟩ := MinimumEquivalentDigraph.list_frames hx
    clear hx
    induction hbs generalizing k with
    | nil =>
      have hnil : step [] = [] := by simp [step]
      simp [Function.iterate_fixed hnil]
    | @cons p a ps as hp ht ih =>
      have ha : bitDecode (ps.map delimit).flatten = some as := by
        change (undelimitBlocks _).bind (List.mapM bitDecode) = _
        rw [undelimitBlocks_flatten_delimit]
        exact List.mapM_eq_some_iff_forall₂.mpr ht
      have he := hmem (decodePack hp ha)
      simp only [List.map_cons, List.flatten_cons, List.nodup_cons]
      by_cases h : a ∈ as
      · have fix : step (delimit p ++ (ps.map delimit).flatten) =
            delimit p ++ (ps.map delimit).flatten := by simp [step, he.mpr h]
        rw [Function.iterate_fixed fix]
        have hn : delimit p ≠ [] := by
          intro hh
          have := length_delimit p
          simp [hh] at this
        simp [hn, h]
      · cases k with
        | zero => simp at hk
        | succ k =>
          rw [Function.iterate_succ_apply, show step (delimit p ++ (ps.map delimit).flatten) =
            (ps.map delimit).flatten by simp [step, mt he.mp h]]
          simpa [h] using ih k (by simpa using hk)
  rw [Function.comp_apply, List.isEmpty_iff]
  apply run l s hs
  rw [length_bitEncode_bits]
  have := decoded_list_length_le hs
  omega

end Decoded

/-! ### The polynomial-time verifier -/

private theorem tableTest : Tests (fun q : Pairs × Pairs => Table q.1 q.2) := by
  have q := Reads.self (α := Pairs × Pairs)
  have row := Reads.self (α := (Pairs × Pairs) × (ℕ × ℕ))
  have cell := Reads.self (α := ((Pairs × Pairs) × (ℕ × ℕ)) × (ℕ × ℕ))
  have p := cell.fst.snd
  have e := cell.snd
  have r := cell.fst.fst.snd
  have inc := q.fst.every (pairMember.pre (row.snd.pair row.fst.snd))
  have closed := row.fst.fst.every ((p.snd.eqNat e.fst).imp
    (pairMember.pre ((p.fst.pair e.snd).pair r)))
  have split := row.fst.fst.someOf ((e.snd.eqNat p.snd).both
    ((p.fst.eqNat e.fst).alt (pairMember.pre ((p.fst.pair e.fst).pair r))))
  exact inc.both (q.snd.every ((row.snd.fst.eqNat row.snd.snd).neg.both (closed.both split)))

private theorem passTest : Tests (fun a : Input => Pass a.1 a.2) := by
  have a := Reads.self (α := Input)
  have n := a.fst.fst
  have E := a.fst.snd.fst
  have K := a.fst.snd.snd
  have V := a.snd.fst
  have R := a.snd.snd.fst
  have T := a.snd.snd.snd.fst
  have m := a.snd.snd.snd.snd.fst
  have d := a.snd.snd.snd.snd.snd.fst
  have b := a.snd.snd.snd.snd.snd.snd
  have zero : Reads (fun _ : Input => (0 : ℕ)) := ⟨_, polyConst [], fun _ => rfl⟩
  have v := (Reads.self (α := Input × ℕ)).snd
  have p := (Reads.self (α := Input × (ℕ × ℕ))).snd
  have e := (Reads.self (α := (Input × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  have t := (Reads.self (α := (Input × ℕ) × (ℕ × ℕ))).snd
  have hE := E.every ((natMember.pre (p.fst.pair V.up)).both (natMember.pre (p.snd.pair V.up)))
  have hT := T.every ((p.fst.ltNat n.up).both ((p.snd.ltNat n.up).both
    (E.up.every ((e.snd.eqNat p.fst.up).neg.both (e.fst.eqNat p.snd.up).neg))))
  have hV := V.every (T.up.someOf (((t.fst.eqNat v.up).alt
    (pairMember.pre ((t.fst.pair v.up).pair R.up.up))).both ((v.up.eqNat t.snd).alt
      (pairMember.pre ((v.up.pair t.snd).pair R.up.up)))))
  refine (zero.ltNat K).both (((distinctTest pairMember).pre E).both
    (((distinctTest natMember).pre V).both ((V.count m).both ?_)))
  exact (m.sum d n).both ((d.sum b K).both ((T.atMost b).both ((V.every (v.ltNat n.up)).both
    (hE.both ((tableTest.pre (E.pair R)).both (hT.both hV))))))

private theorem verifier : ∃ check : Bits × Bits → Bool, IsPolyTime check ∧
    ∀ x w, check (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Pass i c := by
  obtain ⟨run, hrun, spec⟩ := passTest
  let check := fun q : Bits × Bits =>
    (bitDecode (α := FaultDetectionDirectedGraphsInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && run (delimit q.1 ++ q.2)
  refine ⟨check, ?_, fun x w => ?_⟩
  · have nat := polyDecodable_nat
    have pairs := polyDecodable_list (polyDecodable_prod nat nat)
    have inst := polyDecodable_prod nat (polyDecodable_prod pairs nat)
    have cert := polyDecodable_prod (polyDecodable_list nat) (polyDecodable_prod pairs
      (polyDecodable_prod pairs (polyDecodable_prod nat (polyDecodable_prod nat nat))))
    have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have left := polyFirstFrame.comp unframe
    have right := polyAfterFrame.comp unframe
    have machine := combine Bool.and (combine Bool.and (inst _ left) (cert _ right))
      ((polyPack left right).comp hrun)
    apply polyFromRaw machine
    rintro ⟨x, w⟩
    simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
      from rfl, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode, check]
  · cases hi : bitDecode (α := FaultDetectionDirectedGraphsInstance) x with
    | none => simp [check, hi]
    | some i =>
      cases hc : bitDecode (α := Cert) w with
      | none => simp [check, hc]
      | some c => simpa [check, hi, hc] using spec (decodePack hi hc)

/-! ### The certificate length on arbitrary input encodings -/

private theorem short_bound {x : Bits} {i : FaultDetectionDirectedGraphsInstance} {c : Cert}
    (hx : bitDecode x = some i) (hc : Pass i c) (hs : Short i c) :
    (bitEncode c).length ≤ 192 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨V, R, T, m, d, b⟩ := c
  obtain ⟨-, -, -, -, hn, hk, -, hv, -, -, ht, -⟩ := hc
  obtain ⟨hV, hR, hT, hr⟩ := hs
  dsimp only at hn hk hv ht hV hR hT hr
  let L := x.length + 1
  have sizes : n.size ≤ L ∧ K.size ≤ L := by
    obtain ⟨p, q, heq, hp, hq⟩ := decoded_pair_parts hx
    obtain ⟨r, s, h, -, hs⟩ := decoded_pair_parts hq
    have h₁ := MinimumEquivalentDigraph.size_decodeNat_le p
    have h₂ := MinimumEquivalentDigraph.size_decodeNat_le s
    rw [Option.some.inj hp] at h₁
    rw [Option.some.inj hs] at h₂
    dsimp only [L]
    rw [heq, h, List.length_append, List.length_append, length_delimit, length_delimit]
    omega
  have le : E.length ≤ L := Nat.le.step (decoded_middle_list_length_le hx)
  have small : (bitEncode V).length ≤ 2 * L * (2 * L + 1) := by
    apply (list_nat_encode_length_le V L ?_).trans (Nat.mul_le_mul_right _ (by omega))
    exact fun v h => (Nat.size_le_size (hv v h).le).trans sizes.1
  have pairBound (A : Pairs) (ha : A.length ≤ (2 * E.length) ^ 2)
      (h : ∀ p ∈ A, p.1 < n ∧ p.2 < n) :
      (bitEncode A).length ≤ (2 * L) ^ 2 * (2 * (3 * L + 1) + 1) := by
    apply (MinimumEquivalentDigraph.length_encode_list_le A (3 * L + 1) ?_).trans
      (Nat.mul_le_mul_right _ (ha.trans (Nat.pow_le_pow_left (by omega) _)))
    intro p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (h p hp).1.le
    have := Nat.size_le_size (h p hp).2.le
    omega
  have smallR := pairBound R hR hr
  have smallT := pairBound T hT fun p hp => ⟨(ht p hp).1, (ht p hp).2.1⟩
  have sm := (Nat.size_le_size (show m ≤ n by omega)).trans sizes.1
  have sd := (Nat.size_le_size (show d ≤ n by omega)).trans sizes.1
  have sb := (Nat.size_le_size (show b ≤ K by omega)).trans sizes.2
  change (delimit (bitEncode V) ++ (delimit (bitEncode R) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode m) ++ (delimit (bitEncode d) ++ bitEncode b))))).length ≤ 192 * L ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have one : 1 ≤ L := Nat.succ_pos _
  have sqL : L ≤ L ^ 2 := by nlinarith
  have cube : L ^ 2 ≤ L ^ 3 := by nlinarith
  linarith only [one, sqL, cube, small, smallR, smallT, sm, sd, sb]

/-- **FAULT DETECTION IN DIRECTED GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem faultDetectionDirectedGraphs_mem_NP :
    faultDetectionDirectedGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨check, machine, spec⟩ := verifier
  refine ⟨Polynomial.C 192 * (Polynomial.X + 1) ^ 3, check, machine, fun x => ?_⟩
  simp only [spec]
  cases hx : bitDecode (α := FaultDetectionDirectedGraphsInstance) x with
  | none => simp [faultDetectionDirectedGraphsDec, hx]
  | some i =>
    simp only [faultDetectionDirectedGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short_bound hx hc hs, i, c, rfl,
        bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, -, j, c, h, -, hc⟩
      exact (Option.some.inj h).symm ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs
