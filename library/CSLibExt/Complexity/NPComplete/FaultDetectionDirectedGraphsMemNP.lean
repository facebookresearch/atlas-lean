/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FaultDetectionDirectedGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Order.WellFoundedSet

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
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le)
open DecodedInputTests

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

/-! ### The polynomial-time verifier -/

/-- Canonicalize before comparing frames: distinct payloads can decode to the same vertex. -/
private theorem distinctTest {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : Reads l) (hc : PolyCanonical β) :
    Checks (fun a => (l a).Nodup) := by
  obtain ⟨_, hf, he⟩ := hl
  obtain ⟨_, hg, hd⟩ := polyCanonical_list hc
  refine ⟨_, polyDistinctFrames (hf.comp hg), ?_⟩
  intro s a ha
  have hi : Function.Injective (bitEncode (α := β)) := toEncoding.encode_injective
  rw [Function.comp_apply, hd _ _ (he ha), PolyRaw.encode_list,
    distinctFrames_iff (undelimitBlocks_flatten_delimit _), List.nodup_map_iff hi]

private theorem tableTest {E R : Input → Pairs} (he : Reads E) (hr : Reads R) :
    Checks (fun a => Table (E a) (R a)) := by
  unfold Table
  apply Checks.and
  · apply Checks.all he
    exact Checks.edge hr.lift Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.all hr
  apply Checks.and (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
  apply Checks.and
  · apply Checks.all he.lift
    exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.fst).imp
      (Checks.edge hr.lift.lift Reads.self.fst.snd.fst Reads.self.snd.snd)
  · apply Checks.any he.lift
    apply Checks.and (Checks.eq Reads.self.snd.snd Reads.self.fst.snd.snd)
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).or
      (Checks.edge hr.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem passTest : Checks (fun a : Input => Pass a.1 a.2) := by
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
  simp only [Pass]
  apply Checks.and (Checks.lt (Reads.const 0) K)
  apply Checks.and (distinctTest E (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  apply Checks.and (distinctTest V polyCanonical_nat)
  apply Checks.and (Checks.lengthEq V m)
  apply Checks.and (Checks.eq (Decoded.Reads.add m d) n)
  apply Checks.and (Checks.eq (Decoded.Reads.add d b) K)
  apply Checks.and (Checks.lengthLe T b)
  apply Checks.and
  · apply Checks.all V
    exact Checks.lt Reads.self.snd n.lift
  apply Checks.and
  · apply Checks.all E
    exact (Checks.mem Reads.self.snd.fst V.lift).and (Checks.mem Reads.self.snd.snd V.lift)
  apply Checks.and (tableTest E R)
  apply Checks.and
  · apply Checks.all T
    apply Checks.and (Checks.lt Reads.self.snd.fst n.lift)
    apply Checks.and (Checks.lt Reads.self.snd.snd n.lift)
    apply Checks.all E.lift
    exact (Checks.eq Reads.self.snd.snd Reads.self.fst.snd.fst).not.and
      (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.snd).not
  · apply Checks.all V
    apply Checks.any T.lift
    apply Checks.and
    · exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd).or
        (Checks.edge R.lift.lift Reads.self.snd.fst Reads.self.fst.snd)
    · exact (Checks.eq Reads.self.fst.snd Reads.self.snd.snd).or
        (Checks.edge R.lift.lift Reads.self.fst.snd Reads.self.snd.snd)

/-! ### The certificate length on arbitrary input encodings -/

private theorem short_bound {x : List Bool} {i : FaultDetectionDirectedGraphsInstance} {c : Cert}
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
    have h₁ := length_normalizeNat_le p
    have h₂ := length_normalizeNat_le s
    simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      Option.some.inj hp, Option.some.inj hs] at h₁ h₂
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
    apply (length_bitEncode_list_le (l := A) (m := 3 * L + 1) ?_).trans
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
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have inst := polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have cert := polyDecodable_prod (polyDecodable_list nat) (polyDecodable_prod pairs
    (polyDecodable_prod pairs (polyDecodable_prod nat (polyDecodable_prod nat nat))))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ FaultDetectionDirectedGraphsFeasible i)
    (check := Pass) inst cert (Polynomial.C 192 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    passTest (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := FaultDetectionDirectedGraphsInstance) x <;>
      simp [faultDetectionDirectedGraphsDec, hx]
  · obtain ⟨c, hc, hs⟩ := complete h.1 h.2
    exact ⟨c, hc, by simpa using short_bound hx hc hs⟩

end MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs
