/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import Mathlib.Algebra.Order.BigOperators.Group.List
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP

The binary vertex count can be exponentially large. The witness lists only assignments
covering the first graph's edge endpoints, the preimages of the second graph's edge
endpoints and the restricted sources. The two projections of the distinct rows are
injections; extending one to the other by a permutation leaves only isolated vertices
with no restrictions on their images to be matched.

The verifier uses bounded quantification over decoded lists. The closure proofs below
carry the raw encoding of the current context through a loop over frames, so even
noncanonical encodings are checked by value.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Table := List (ℕ × ℕ)

private def linked (es : Table) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

private def Valid (i : GraphIsomorphismWithRestrictionsInstance) (t : Table) : Prop :=
  (∀ p ∈ t, p.1 < i.1 ∧ p.2 < i.1 ∧ p ∉ i.2.2.2) ∧
  (∀ p ∈ t, ∀ q ∈ t, (p.1 = q.1 ↔ p.2 = q.2) ∧
    (linked i.2.1 p.1 q.1 ↔ linked i.2.2.1 p.2 q.2)) ∧
  (∀ e ∈ i.2.1, (∃ p ∈ t, p.1 = e.1) ∧ (∃ p ∈ t, p.1 = e.2)) ∧
  (∀ e ∈ i.2.2.1, (∃ p ∈ t, p.2 = e.1) ∧ (∃ p ∈ t, p.2 = e.2)) ∧
  ∀ r ∈ i.2.2.2, ∃ p ∈ t, p.1 = r.1

/-! ### Polynomial-time checks on decoded values -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- A projection may return the actual payload rather than re-encode its value.
private def Reads (f : α → β) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ {x a}, bitDecode x = some a →
    bitDecode (F x) = some (f a)

-- The caller checks that the input decodes before using this predicate.
private def Checks (P : α → Prop) : Prop :=
  ∃ F : List Bool → Bool, IsPolyTime F ∧ ∀ {x a}, bitDecode x = some a → (F x = true ↔ P a)

private theorem Reads.self : Reads (fun a : α => a) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun h => h⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨F, hF, e⟩ := h
  exact ⟨_, hF.comp polyFirstFrame, fun hx => (decode_pair_fields (e hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨F, hF, e⟩ := h
  exact ⟨_, hF.comp polyAfterFrame, fun hx => (decode_pair_fields (e hx)).2⟩

private theorem pack_decode {x y : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hx, hy, Option.map_some]

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨F, hF, e⟩ := hf
  obtain ⟨G, hG, d⟩ := hg
  exact ⟨_, polyPack hF hG, fun hx => pack_decode (e hx) (d hx)⟩

private theorem Checks.and {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun a => P a ∧ Q a := by
  obtain ⟨F, hF, e⟩ := hp
  obtain ⟨G, hG, d⟩ := hq
  refine ⟨_, combine Bool.and hF hG, fun hx => ?_⟩
  simp only [Bool.and_eq_true, e hx, d hx]

private theorem Checks.not {P : α → Prop} (hp : Checks P) : Checks fun a => ¬P a := by
  obtain ⟨F, hF, e⟩ := hp
  refine ⟨_, polyNotB hF, fun hx => ?_⟩
  simp [← e hx]

private theorem Checks.or {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun a => P a ∨ Q a := by
  obtain ⟨F, hF, e⟩ := hp
  obtain ⟨G, hG, d⟩ := hq
  refine ⟨_, combine Bool.or hF hG, fun hx => ?_⟩
  simp only [Bool.or_eq_true, e hx, d hx]

private theorem Checks.iff {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun a => P a ↔ Q a := by
  have he : (fun a => P a ↔ Q a) = fun a => (P a ∧ Q a) ∨ (¬P a ∧ ¬Q a) := by
    funext a
    exact propext (by tauto)
  rw [he]
  exact (hp.and hq).or (hp.not.and hq.not)

private theorem Checks.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a < g a := by
  obtain ⟨F, hF, e⟩ := hf
  obtain ⟨G, hG, d⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e hx), Option.some.inj (d hx)]

private theorem Checks.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  obtain ⟨F, hF, e⟩ := hf
  obtain ⟨G, hG, d⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (e hx), Option.some.inj (d hx)]

private theorem Checks.all {l : α → List β} {P : α → β → Prop} (hl : Reads l)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun a => ∀ b ∈ l a, P a b := by
  classical
  obtain ⟨L, hL, d⟩ := hl
  obtain ⟨F, hF, e⟩ := hp
  let test := fun x y => F (delimit x ++ y)
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hF)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) hL, ?_⟩
  intro x a hx
  rw [allF_decode (d hx) (Q := fun b => decide (P a b))]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact e (pack_decode hx hy)

private theorem Checks.existsMem {l : α → List β} {P : α → β → Prop} (hl : Reads l)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun a => ∃ b ∈ l a, P a b := by
  simpa only [not_forall, not_not, exists_prop] using
    (Checks.all (P := fun a b => ¬ P a b) hl hp.not).not

private theorem Checks.mem {f : α → ℕ × ℕ} {l : α → Table} (hf : Reads f) (hl : Reads l) :
    Checks fun a => f a ∈ l a := by
  obtain ⟨F, hF, e⟩ := hf
  have h : Reads (fun z : α × (ℕ × ℕ) => f z.1) :=
    ⟨_, polyFirstFrame.comp hF, fun hx => e (decode_pair_fields hx).1⟩
  have h' := Checks.existsMem (P := fun a b => (f a).1 = b.1 ∧ (f a).2 = b.2) hl
    ((Checks.eq h.fst Reads.self.snd.fst).and (Checks.eq h.snd Reads.self.snd.snd))
  simpa [← Prod.ext_iff] using h'

open GraphColoring.Verification

-- Colour each vertex by itself. The colour pairs are then exactly the input edges,
-- so the GRAPH COLORING verifier checks well-formedness without a separate witness.
private theorem identity_colors (n : ℕ) (es : Table) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, true_and, allPairs_iff, List.pairwise_map]
  refine ⟨⟨eq_or_ne n 0, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e d} he hd hne => (pairOk_iff _ _).mpr ?_
    refine ⟨fun H => hne (Prod.ext H.1 H.2), fun H => ?_, id, id, id, id⟩
    have rev : (d.2, d.1) = e := Prod.ext H.1.symm H.2.symm
    exact (hw d hd).2.2.2 (rev.symm ▸ he)

private theorem Checks.graph {n : α → ℕ} {l : α → Table} (hn : Reads n) (hl : Reads l) :
    Checks fun a => GraphColoring.WellFormed (n a, l a, n a) := by
  obtain ⟨N, hN, en⟩ := hn
  obtain ⟨L, hL, el⟩ := hl
  refine ⟨_, (StreamScan.polyPair (polyPack hN (polyPack hL hN)) hL).comp
    isPolyTime_gcCheck, ?_⟩
  intro x a hx
  have h := pack_decode (en hx) (pack_decode (el hx) (en hx))
  simp only [Function.comp_apply, gcCheck, h, el hx, identity_colors]

end

private theorem checks_valid : Checks fun z : GraphIsomorphismWithRestrictionsInstance × Table =>
    WellFormed z.1 ∧ Valid z.1 z.2 := by
  unfold WellFormed Valid linked
  refine Checks.and (Checks.and (Checks.graph Reads.self.fst.fst Reads.self.fst.snd.fst)
    (Checks.and (Checks.graph Reads.self.fst.fst Reads.self.fst.snd.snd.fst) ?_)) ?_
  all_goals repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.existsMem
    | apply Checks.iff
    | apply Checks.or
    | apply Checks.not
    | apply Checks.mem
    | apply Checks.lt
    | apply Checks.eq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Reads.pair

/-! ### Extending the certificate -/

private theorem adj_iff_linked {n : ℕ} (es : Table) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔ linked es u.val v.val := by
  exact and_congr (not_congr Fin.val_inj.symm) Iff.rfl

private theorem covered {es : Table} {P : ℕ → Prop}
    (h : ∀ e ∈ es, P e.1 ∧ P e.2) {u v : ℕ} (he : linked es u v) : P u ∧ P v := by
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
      linked i.2.1 u.val v.val ↔ linked i.2.2.1 (σ u).val (σ v).val := by
    obtain ⟨p, hm, hu⟩ := hu
    obtain ⟨q, hn, hv⟩ := hv
    simpa only [hu, hv, (row p hm u).mp hu, (row q hn v).mp hv] using (hp p hm q hn).2
  have iso : ∀ u v, (Graph₂ i).Adj (σ u) (σ v) ↔ (Graph₁ i).Adj u v := by
    intro u v
    rw [Graph₁, Graph₂, adj_iff_linked, adj_iff_linked]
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
    exact (adj_iff_linked _ u v).symm.trans
      (π.map_rel_iff.symm.trans (adj_iff_linked _ (π u) (π v)))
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
  rw [GraphColoring.Verification.encoded_pairs_length]
  have hs (k : ℕ) (hk : k ∈ t.map fun p => 4 * p.1.size + 2 * p.2.size + 3) :
      k ≤ 6 * n.size + 3 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have h₁ : p.1.size ≤ n.size := Nat.size_le_size (ht.1 p hp).1.le
    have h₂ : p.2.size ≤ n.size := Nat.size_le_size (ht.1 p hp).2.1.le
    omega
  apply (List.sum_le_length_nsmul _ _ hs).trans
  rw [smul_eq_mul, List.length_map]
  have hE := decoded_list_length_le hU
  have hF := decoded_list_length_le hV
  have hR := decoded_list_length_le hW
  dsimp only at hlen
  simp only [List.length_append, length_delimit]
  set m := 2 * N.length + 1 + (2 * U.length + 1 + (2 * V.length + 1 + W.length))
  have h : t.length * (6 * n.size + 3) ≤ (2 * m) * (6 * m + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

-- A raw check has no obligations off its decoding domain. Reject decoding failures explicitly.
private def verify (f : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphIsomorphismWithRestrictionsInstance) q.1).isSome &&
    (bitDecode (α := Table) q.2).isSome && f (delimit q.1 ++ q.2)

private theorem poly_verify {f : List Bool → Bool} (hf : IsPolyTime f) : IsPolyTime (verify f) := by
  have ht : PolyDecodable Table :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht (polyDecodable_prod ht ht))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw)) ((polyPack hx hw).comp hf)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphIsomorphismWithRestrictions_mem_NP :
    graphIsomorphismWithRestrictionsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, h⟩ := checks_valid
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify f, poly_verify hf, fun x => ?_⟩
  cases hx : bitDecode (α := GraphIsomorphismWithRestrictionsInstance) x with
  | none => simp [graphIsomorphismWithRestrictionsDec, hx, verify]
  | some i =>
    simp only [graphIsomorphismWithRestrictionsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hπ⟩
      obtain ⟨t, ht, hl⟩ := valid_complete hw hπ
      refine ⟨bitEncode t, by simpa using table_bound hx ht hl, ?_⟩
      have ha := (h (pack_decode hx (bitDecode_bitEncode t))).mpr ⟨hw, ht⟩
      simp [verify, hx, bitDecode_bitEncode, ha]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Table) w with
      | none => simp [verify, hw] at hv
      | some t =>
        have ha : f (delimit x ++ w) = true := (Bool.and_eq_true_iff.mp hv).2
        obtain ⟨hi, ht⟩ := (h (pack_decode hx hw)).mp ha
        exact ⟨hi, valid_sound ht⟩

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
