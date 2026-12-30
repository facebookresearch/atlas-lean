/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fintype
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import Mathlib.Algebra.Order.BigOperators.Group.List
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# Isomorphism certificates for sparse directed graphs

Only endpoints of in-range edges are active. Numbering these vertices in increasing order gives
a graph with the same isomorphism type up to isolated vertices. The NP certificate lists just
the corresponding active labels. Its checker operates on the original bit strings, including
noncanonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal

/-- A directed edge list; repeated and out-of-range pairs are allowed. -/
abbrev Edges := List (ℕ × ℕ)

/-- Convert an in-range pair of natural labels to vertices, dropping other pairs. -/
def edge? (n : ℕ) (p : ℕ × ℕ) : Option (Fin n × Fin n) :=
  if h : p.1 < n ∧ p.2 < n then some (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none

/-- The directed input edges whose endpoints are both vertices. -/
def inRange (n : ℕ) (es : Edges) := es.filterMap (edge? n)

private theorem mem_inRange {n : ℕ} {es : Edges} {u v : Fin n} :
    (u, v) ∈ inRange n es ↔ (u.val, v.val) ∈ es := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, he, hp⟩ := List.mem_filterMap.mp h
    unfold edge? at hp
    split at hp
    · cases hp
      exact he
    · contradiction
  · intro h
    exact List.mem_filterMap.mpr ⟨(u.val, v.val), h, by simp [edge?, u.isLt, v.isLt]⟩

/-- The deduplicated endpoints of edges entirely inside the vertex set. -/
def active (n : ℕ) (es : Edges) : Finset (Fin n) :=
  let l := inRange n es
  (l.map Prod.fst ++ l.map Prod.snd).toFinset

/-- A vertex is active precisely when it occurs in an incoming or outgoing in-range edge. -/
theorem mem_active {n : ℕ} {es : Edges} {u : Fin n} :
    u ∈ active n es ↔ (∃ v : Fin n, (u.val, v.val) ∈ es) ∨ ∃ v : Fin n, (v.val, u.val) ∈ es := by
  simp only [active, List.mem_toFinset, List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact Or.inl ⟨b, mem_inRange.mp hab⟩
    · exact Or.inr ⟨a, mem_inRange.mp hab⟩
  · rintro (⟨v, h⟩ | ⟨v, h⟩)
    · exact Or.inl ⟨u, v, mem_inRange.mpr h, rfl⟩
    · exact Or.inr ⟨v, u, mem_inRange.mpr h, rfl⟩

/-- At most two distinct active labels are contributed by each edge. -/
theorem active_card_le (n : ℕ) (es : Edges) : (active n es).card ≤ 2 * es.length := by
  unfold active
  apply (List.toFinset_card_le _).trans
  simp only [List.length_append, List.length_map]
  have h := List.length_filterMap_le (edge? n) es
  dsimp only [inRange]
  omega

/-- A permutation preserving and reflecting the directed edge relation. -/
abbrev Iso (n : ℕ) (es fs : Edges) :=
  ∃ e : Equiv.Perm (Fin n), ∀ a b, (a.val, b.val) ∈ es ↔ ((e a).val, (e b).val) ∈ fs

private theorem active_iff_image {n : ℕ} {es fs : Edges} (e : Equiv.Perm (Fin n))
    (h : ∀ a b, (a.val, b.val) ∈ es ↔ ((e a).val, (e b).val) ∈ fs) {u : Fin n} :
    u ∈ active n es ↔ e u ∈ active n fs := by
  rw [mem_active, mem_active]
  constructor
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact Or.inl ⟨e v, (h _ _).mp hv⟩
    · exact Or.inr ⟨e v, (h _ _).mp hv⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact Or.inl ⟨e.symm v, (h _ _).mpr (by simpa using hv)⟩
    · exact Or.inr ⟨e.symm v, (h _ _).mpr (by simpa using hv)⟩

/-- An adjacency-preserving equivalence on the active vertices. -/
abbrev ActiveIso (n : ℕ) (es fs : Edges) :=
  ∃ e : ↥(active n es) ≃ ↥(active n fs), ∀ a b,
    (a.val.val, b.val.val) ∈ es ↔ ((e a).val.val, (e b).val.val) ∈ fs

private theorem iso_iff_activeIso {n : ℕ} {es fs : Edges} : Iso n es fs ↔ ActiveIso n es fs := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e.subtypeEquiv (fun u => active_iff_image e h (u := u)), fun a b => h a.val b.val⟩
  · rintro ⟨e, h⟩
    refine ⟨e.extendSubtype, fun a b => ?_⟩
    have both {u v : Fin n} {l : Edges} (he : (u.val, v.val) ∈ l) :
        u ∈ active n l ∧ v ∈ active n l :=
      ⟨mem_active.mpr (Or.inl ⟨v, he⟩), mem_active.mpr (Or.inr ⟨u, he⟩)⟩
    by_cases ha : a ∈ active n es
    · by_cases hb : b ∈ active n es
      · simpa only [e.extendSubtype_apply_of_mem a ha, e.extendSubtype_apply_of_mem b hb] using
          (h ⟨a, ha⟩ ⟨b, hb⟩)
      · exact iff_of_false (fun he => hb (both he).2)
          (fun he => e.extendSubtype_not_mem b hb (both he).2)
    · exact iff_of_false (fun he => ha (both he).1)
        (fun he => e.extendSubtype_not_mem a ha (both he).1)

/-- The directed edge relation on sorted active-vertex indices. -/
def compressed {n m : ℕ} (es : Edges) (hm : (active n es).card = m) (a b : Fin m) : Prop :=
  (((active n es).orderEmbOfFin hm a).val, ((active n es).orderEmbOfFin hm b).val) ∈ es

/-- Two graphs are isomorphic precisely when their active vertex counts agree and their
compressed relations are isomorphic. -/
theorem iso_iff_compressed {n : ℕ} {es fs : Edges} : Iso n es fs ↔
    ∃ h : (active n fs).card = (active n es).card, ∃ e : Equiv.Perm (Fin (active n es).card),
      ∀ a b, compressed es rfl a b ↔ compressed fs h (e a) (e b) := by
  rw [iso_iff_activeIso]
  let s := (active n es).orderIsoOfFin rfl |>.toEquiv
  constructor
  · rintro ⟨g, hg⟩
    have h : (active n fs).card = (active n es).card := by simpa using Fintype.card_congr g.symm
    let t := (active n fs).orderIsoOfFin h |>.toEquiv
    refine ⟨h, s.trans (g.trans t.symm), fun a b => ?_⟩
    change ((s a).val.val, (s b).val.val) ∈ es ↔
      ((t (t.symm (g (s a)))).val.val, (t (t.symm (g (s b)))).val.val) ∈ fs
    simpa only [Equiv.apply_symm_apply] using hg (s a) (s b)
  · rintro ⟨h, e, he⟩
    let t := (active n fs).orderIsoOfFin h |>.toEquiv
    refine ⟨s.symm.trans (e.trans t), fun a b => ?_⟩
    have hc := he (s.symm a) (s.symm b)
    change ((s (s.symm a)).val.val, (s (s.symm b)).val.val) ∈ es ↔
      ((t (e (s.symm a))).val.val, (t (e (s.symm b))).val.val) ∈ fs at hc
    simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using hc

/-- The binary vertex count and the two input edge lists. -/
abbrev Instance := ℕ × Edges × Edges

/-- Each endpoint of an in-range edge occurs in the indicated column. -/
def Covers (n : ℕ) (es t : Edges) (col : ℕ × ℕ → ℕ) : Prop :=
  ∀ e ∈ es, e.1 < n → e.2 < n → (∃ p ∈ t, col p = e.1) ∧ (∃ p ∈ t, col p = e.2)

/-- A bounded partial bijection table covering every relevant endpoint and respecting adjacency. -/
def Valid (i : Instance) (t : Edges) : Prop :=
  (∀ p ∈ t, p.1 < i.1 ∧ p.2 < i.1) ∧
  (∀ p ∈ t, ∀ q ∈ t, (p.1 = q.1 ↔ p.2 = q.2) ∧
    ((p.1, q.1) ∈ i.2.1 ↔ (p.2, q.2) ∈ i.2.2)) ∧
  Covers i.1 i.2.1 t Prod.fst ∧ Covers i.1 i.2.2 t Prod.snd

/-- A valid table extends to an isomorphism of the two directed graphs. -/
theorem valid_sound {n : ℕ} {es fs t : Edges} (h : Valid (n, es, fs) t) : Iso n es fs := by
  obtain ⟨bound, row, fromEs, fromFs⟩ := h
  let l (p : ↥t.toFinset) : Fin n := ⟨p.val.1, (bound p.val (List.mem_toFinset.mp p.property)).1⟩
  let r (p : ↥t.toFinset) : Fin n := ⟨p.val.2, (bound p.val (List.mem_toFinset.mp p.property)).2⟩
  have eq (p q : ↥t.toFinset) := (row p.val (List.mem_toFinset.mp p.property) q.val
    (List.mem_toFinset.mp q.property)).1
  obtain ⟨σ, extend⟩ := Equiv.Perm.exists_extending_pair l r
    (fun p q e => Subtype.ext (Prod.ext (congrArg Fin.val e) ((eq p q).mp (congrArg Fin.val e))))
    (fun p q e => Subtype.ext (Prod.ext ((eq p q).mpr (congrArg Fin.val e)) (congrArg Fin.val e)))
  have matchCol (p : ℕ × ℕ) (hp : p ∈ t) (a : Fin n) : p.1 = a.val ↔ p.2 = (σ a).val := by
    let s : ↥t.toFinset := ⟨p, List.mem_toFinset.mpr hp⟩
    change (l s).val = a.val ↔ (r s).val = (σ a).val
    rw [← extend, Fin.val_inj, Fin.val_inj, σ.injective.eq_iff]
  have checkRows (a b : Fin n) {p q : ℕ × ℕ} (hp : p ∈ t) (hq : q ∈ t)
      (ha : p.1 = a.val) (hb : q.1 = b.val) :
      (a.val, b.val) ∈ es ↔ ((σ a).val, (σ b).val) ∈ fs := by
    simpa only [ha, hb, (matchCol p hp a).mp ha, (matchCol q hq b).mp hb] using (row p hp q hq).2
  refine ⟨σ, fun a b => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := fromEs _ he a.isLt b.isLt
    exact (checkRows a b hp hq ha hb).mp he
  · obtain ⟨⟨p, hp, ha⟩, ⟨q, hq, hb⟩⟩ := fromFs _ he (σ a).isLt (σ b).isLt
    exact (checkRows a b hp hq ((matchCol p hp a).mpr ha) ((matchCol q hq b).mpr hb)).mpr he

/-- An isomorphism restricts to a valid table with one row per active vertex. -/
theorem valid_complete {n : ℕ} {es fs : Edges} (hi : Iso n es fs) :
    ∃ t, Valid (n, es, fs) t ∧ t.length = (active n es).card := by
  obtain ⟨σ, adj⟩ := hi
  let vs := (active n es).sort
  let t := vs.map (fun a => (a.val, (σ a).val))
  have first (a : Fin n) (ha : a ∈ active n es) : (a.val, (σ a).val) ∈ t :=
    List.mem_map.mpr ⟨a, (Finset.mem_sort _).mpr ha, rfl⟩
  have left (a : Fin n) (ha : a ∈ active n es) : ∃ p ∈ t, p.1 = a.val :=
    ⟨_, first a ha, rfl⟩
  have right (b : Fin n) (hb : b ∈ active n fs) : ∃ p ∈ t, p.2 = b.val := by
    have h : σ (σ.symm b) ∈ active n fs := by simpa only [Equiv.apply_symm_apply] using hb
    exact ⟨_, first _ ((active_iff_image σ adj (u :=
        σ.symm b)).mpr h), congrArg Fin.val (σ.apply_symm_apply b)⟩
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, by simp [t, vs]⟩
  · intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨a.isLt, (σ a).isLt⟩
  · intro p hp q hq
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨by simp only [Fin.val_inj, σ.injective.eq_iff], adj a b⟩
  · rintro ⟨u, v⟩ he hu hv
    exact ⟨left ⟨u, hu⟩ (mem_active.mpr (Or.inl ⟨⟨v, hv⟩, he⟩)),
      left ⟨v, hv⟩ (mem_active.mpr (Or.inr ⟨⟨u, hu⟩, he⟩))⟩
  · rintro ⟨u, v⟩ he hu hv
    exact ⟨right ⟨u, hu⟩ (mem_active.mpr (Or.inl ⟨⟨v, hv⟩, he⟩)),
      right ⟨v, hv⟩ (mem_active.mpr (Or.inr ⟨⟨u, hu⟩, he⟩))⟩

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding

/-- A valid table with one row per active vertex has quadratic encoded length. -/
theorem size_bound {x : List Bool} {n : ℕ} {es fs t : Edges}
    (hx : bitDecode x = some (n, es, fs)) (hb : ∀ p ∈ t, p.1 < n ∧ p.2 < n)
    (hl : t.length = (active n es).card) : (bitEncode t).length ≤ 12 * (x.length + 1) ^ 2 := by
  obtain ⟨N, rest, rfl, hN, hrest⟩ := decoded_pair_parts hx
  have hn : n.size ≤ N.length + 1 := by
    rw [← (Option.some.inj hN : decodeNat N = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le N
  rw [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.encoded_pairs_length]
  have bound (k : ℕ) (hk : k ∈ t.map fun p => 4 * p.1.size + 2 * p.2.size + 3) :
      k ≤ 6 * n.size + 3 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have h₁ := Nat.size_le_size (hb p hp).1.le
    have h₂ := Nat.size_le_size (hb p hp).2.le
    omega
  apply (List.sum_le_length_nsmul _ _ bound).trans
  rw [smul_eq_mul, List.length_map]
  have h₁ := active_card_le n es
  have h₂ := decoded_fst_list_length_le hrest
  simp only [List.length_append, length_delimit]
  set l := 2 * N.length + 1 + rest.length
  have h : t.length * (6 * n.size + 3) ≤ (2 * l) * (6 * l + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

open MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound
  (Tests Reads readsId)

private theorem polyNeg {A : Type} [BitstringEncoding A] {P : A → Prop} (hp : Tests P) :
    Tests (fun a => ¬P a) := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, FrameLoop.polyNotB hf, fun x a hx => by simp [← h x a hx]⟩

private theorem polyImp {A : Type} [BitstringEncoding A] {P Q : A → Prop}
    (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simp only [imp_iff_not_or]
  exact (polyNeg hp).or hq

private theorem polyIff {A : Type} [BitstringEncoding A] {P Q : A → Prop}
    (hP : Tests P) (hQ : Tests Q) : Tests (fun a => P a ↔ Q a) := by
  simpa only [iff_iff_implies_and_implies] using (polyImp hP hQ).and (polyImp hQ hP)

private theorem testsArc {A : Type} [BitstringEncoding A] {E : A → Edges} {u v : A → ℕ}
    (hE : Reads E) (hu : Reads u) (hv : Reads v) : Tests (fun a => (u a, v a) ∈ E a) := by
  have ht := hE.ex (p := fun a e => e.1 = u a ∧ e.2 = v a)
    ((readsId.snd.fst.eq hu.up).and (readsId.snd.snd.eq hv.up))
  simpa only [Prod.exists, exists_and_left, exists_eq_right, exists_eq_left, and_assoc,
    and_left_comm, and_comm] using ht

private theorem tests_valid : Tests fun z : Instance × Edges => Valid z.1 z.2 := by
  unfold Valid Covers
  repeat' first
    | apply Tests.and
    | apply polyIff
    | apply polyImp
    | apply Reads.all
    | apply Reads.ex
    | apply testsArc
    | apply Reads.eq
    | apply Reads.lt
    | exact readsId
    | apply Reads.fst
    | apply Reads.snd

open FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private theorem pair_decoded {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {x w : List Bool} {a : A} {b : B} (hx : bitDecode x = some a) (hw : bitDecode w = some b) :
    bitDecode (delimit x ++ w) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hw]

/-- There is a polynomial-time verifier for the sparse table, rejecting undecodable inputs and
witnesses. -/
theorem hasVerifier : ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ Valid i t := by
  obtain ⟨test, ht, spec⟩ := tests_valid
  let V := fun q : List Bool × List Bool => (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Edges) q.2).isSome && test (delimit q.1 ++ q.2)
  have d : PolyDecodable Edges :=
      polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have di : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat (polyDecodable_prod d d)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (di _ hx) (d _ hw))
      ((polyPack hx hw).comp ht)
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Edges) w with
      | none => simp [V, hw]
      | some t => simp [V, hx, hw, spec _ _ (pair_decoded hx hw)]

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal
