/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CubicalGraphRecognitionDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CUBICAL GRAPH RECOGNITION belongs to NP

The theorem `cubicalGraphRecognition_mem_NP` uses a certificate of cube labels for the
vertices that occur in the edge list. Only coordinates needed to distinguish those vertices
are retained.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition

open BitstringEncoding Function
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × Bits
private abbrev Certificate := ℕ × List Row

private def adjacentRows (a b : Bits) : Bool := decide ((List.zipWith xor a b).count true = 1)

-- The certificate is a dimension and a list of rows, each a vertex with its cube label.
private def check (i : CubicalGraphRecognitionInstance) (c : Certificate) : Bool :=
  decide (i.2.dedup = i.2) &&
    i.2.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2)) &&
    c.2.all (fun r => decide (r.2.length = c.1)) &&
    c.2.all (fun r => c.2.all fun t => decide (decide (r.1 = t.1) = decide (r.2 = t.2))) &&
    i.2.all fun e => c.2.any fun r => c.2.any fun t =>
      decide (r.1 = e.1) && decide (t.1 = e.2) && adjacentRows r.2 t.2

private theorem polyAdjacentRows {α : Type} [BitstringEncoding α] {a b : α → Bits}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun x => adjacentRows (a x) (b x) := by
  have hz : PolyRaw fun x => List.zipWith xor (a x) (b x) :=
    (ha.pair hb).comp (.of_bitsPair ZipXor.isPolyTime_zipWith_xor)
  simp only [adjacentRows, List.count_eq_length_filter, beq_true]
  fun_prop

private theorem polyCheck :
    PolyRaw fun z : CubicalGraphRecognitionInstance × Certificate => check z.1 z.2 := by
  have h : PolyRaw fun q : (((CubicalGraphRecognitionInstance × Certificate) × Edge) × Row) × Row =>
      adjacentRows q.1.2.2 q.2.2 := polyAdjacentRows (by fun_prop) (by fun_prop)
  unfold check
  fun_prop

private def ValidCertificate (es : List Edge) (d : ℕ) (rs : List Row) : Prop :=
  (∀ r ∈ rs, r.2.length = d) ∧
    (∀ r ∈ rs, ∀ t ∈ rs, r.1 = t.1 ↔ r.2 = t.2) ∧
    ∀ e ∈ es, ∃ a b : Bits, (e.1, a) ∈ rs ∧ (e.2, b) ∈ rs ∧ adjacentRows a b = true

private theorem check_iff {i : CubicalGraphRecognitionInstance} {c : Certificate} :
    check i c = true ↔ WellFormed i ∧ ValidCertificate i.2 c.1 c.2 := by
  have hc (e : Edge) : (∃ r ∈ c.2, ∃ t ∈ c.2, r.1 = e.1 ∧ t.1 = e.2 ∧
      adjacentRows r.2 t.2 = true) ↔
      ∃ a b : Bits, (e.1, a) ∈ c.2 ∧ (e.2, b) ∈ c.2 ∧ adjacentRows a b = true := by
    constructor
    · rintro ⟨⟨_, a⟩, ha, ⟨_, b⟩, hb, rfl, rfl, h⟩
      exact ⟨a, b, ha, hb, h⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨_, ha, _, hb, rfl, rfl, h⟩
  simp only [check, ValidCertificate, WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.dedup_eq_self, decide_eq_decide, and_assoc, hc, ne_eq]

private theorem adjacentRows_ofFn {d : ℕ} (f g : Fin d → Bool) :
    adjacentRows (List.ofFn f) (List.ofFn g) = true ↔ (SimpleGraph.hypercubeGraph d).Adj f g := by
  have hz {n : ℕ} (a b : Fin n → Bool) :
      List.zipWith xor (List.ofFn a) (List.ofFn b) = List.ofFn (fun j => xor (a j) (b j)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.ofFn_succ, List.zipWith_cons_cons]
      rw [ih]
  classical
  rw [adjacentRows, decide_eq_true_eq, hz, List.count_ofFn, Finset.card_eq_one,
    SimpleGraph.hypercubeGraph_adj]
  have hxor (a b : Bool) : xor a b = true ↔ a ≠ b := by cases a <;> cases b <;> decide
  constructor
  · rintro ⟨j, hj⟩
    have hk (k : Fin d) : f k ≠ g k ↔ k = j := by
      have h := Finset.ext_iff.mp hj k
      simpa [hxor] using h
    exact ⟨j, (hk j).mpr rfl, fun k => (hk k).mp⟩
  · rintro ⟨j, hj, huniq⟩
    refine ⟨j, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hxor]
    exact ⟨huniq k, fun h => h.symm ▸ hj⟩

private def active (es : List Edge) : Finset ℕ :=
  (es.flatMap fun e => [e.1, e.2]).toFinset

private theorem mem_active {es : List Edge} {v : ℕ} :
    v ∈ active es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp [active, List.mem_flatMap]

private theorem active_card (es : List Edge) : (active es).card ≤ 2 * es.length := by
  have hlen (l : List Edge) : (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        ih, Nat.mul_succ]
      omega
  exact (List.toFinset_card_le _).trans (hlen es).le

private theorem active_lt {i : CubicalGraphRecognitionInstance} (hw : WellFormed i)
    {v : ℕ} (hv : v ∈ active i.2) : v < i.1 := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_active.mp hv
  · exact (hw.2 e he).1
  · exact (hw.2 e he).2.1

private theorem listed_adj {i : CubicalGraphRecognitionInstance} (hw : WellFormed i)
    {e : Edge} (he : e ∈ i.2) :
    (Graph i).Adj (⟨e.1, (hw.2 e he).1⟩ : Fin i.1) ⟨e.2, (hw.2 e he).2.1⟩ :=
  ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩

private theorem sparseLabels (i : CubicalGraphRecognitionInstance) (hw : WellFormed i)
    (hf : CubicalGraphRecognitionFeasible i) :
    ∃ d ≤ (active i.2).card ^ 2, ∃ f : ↥(active i.2) → Fin d → Bool,
      Injective f ∧ ∀ (u v : ↥(active i.2)), (u.val, v.val) ∈ i.2 →
        (SimpleGraph.hypercubeGraph d).Adj (f u) (f v) := by
  classical
  obtain ⟨m, ⟨f⟩⟩ := hf
  let A := ↥(active i.2)
  let lift (v : A) : Fin i.1 := ⟨v.val, active_lt hw v.property⟩
  have hinj : Injective (fun v : A => f (lift v)) :=
    f.injective.comp (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  -- Every edge's unique differing coordinate is selected by its two endpoints.
  let pairs := (Finset.univ : Finset (A × A)).filter fun p => p.1 ≠ p.2
  have hdiff (p : ↥pairs) : ∃ j : Fin m, f (lift p.val.1) j ≠ f (lift p.val.2) j := by
    have hne := (Finset.mem_filter.mp p.property).2
    exact Function.ne_iff.mp (fun h => hne (hinj h))
  let pick (p : ↥pairs) := Classical.choose (hdiff p)
  let used := Finset.univ.image pick
  let project (j : Fin used.card) : Fin m := (used.equivFin.symm j).val
  have hproject : Injective project :=
    Subtype.val_injective.comp used.equivFin.symm.injective
  have sep {u v : A} (h : u ≠ v) :
      ∃ j, f (lift u) (project j) ≠ f (lift v) (project j) := by
    let p : ↥pairs := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hp : pick p ∈ used := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    refine ⟨used.equivFin ⟨pick p, hp⟩, ?_⟩
    simpa [project, pick, p] using Classical.choose_spec (hdiff p)
  refine ⟨used.card, ?_, fun v j => f (lift v) (project j), ?_, ?_⟩
  · calc
      used.card ≤ pairs.card := Finset.card_image_le.trans (by simp)
      _ ≤ (active i.2).card ^ 2 := by
        simpa [A, pow_two] using Finset.card_filter_le
          (s := (Finset.univ : Finset (A × A))) (fun p => p.1 ≠ p.2)
  · intro u v h
    by_contra hn
    obtain ⟨j, hj⟩ := sep hn
    exact hj (congrFun h j)
  · intro u v he
    have hUV : (Graph i).Adj (lift u) (lift v) := listed_adj hw he
    rw [SimpleGraph.hypercubeGraph_adj]
    obtain ⟨_, _, huniq⟩ := (SimpleGraph.hypercubeGraph_adj _ _ _).mp (f.toHom.map_rel hUV)
    obtain ⟨k, hk⟩ := sep (fun h => hUV.ne (congrArg lift h))
    exact ⟨k, hk, fun l hl => hproject ((huniq _ hl).trans (huniq _ hk).symm)⟩

private theorem validCertificate_sound {i : CubicalGraphRecognitionInstance}
    {d : ℕ} {rs : List Row} (h : ValidCertificate i.2 d rs) :
    CubicalGraphRecognitionFeasible i := by
  classical
  have hex {v : ℕ} (hv : v ∈ active i.2) : ∃ b : Bits, (v, b) ∈ rs := by
    obtain ⟨e, he, rfl | rfl⟩ := mem_active.mp hv <;>
      obtain ⟨a, b, ha, hb, _⟩ := h.2.2 e he
    · exact ⟨a, ha⟩
    · exact ⟨b, hb⟩
  let row (v : ↥(active i.2)) := Classical.choose (hex v.property)
  have hmem (v : ↥(active i.2)) : (v.val, row v) ∈ rs := Classical.choose_spec (hex v.property)
  have hlen (v : ↥(active i.2)) : (row v).length = d := h.1 _ (hmem v)
  let core (v : ↥(active i.2)) (j : Fin d) : Bool :=
    (row v)[j.val]'(by rw [hlen v]; exact j.isLt)
  have hof (v : ↥(active i.2)) : List.ofFn (core v) = row v := by
    apply List.ext_getElem
    · simp [hlen v]
    · intro k hk _
      simp [core]
  have hinj : Injective core := by
    intro u v huv
    apply Subtype.ext
    exact (h.2.1 _ (hmem u) _ (hmem v)).mpr (by rw [← hof u, ← hof v, huv])
  -- Allocate an extra coordinate for each isolated vertex in the embedding.
  -- These coordinates are absent from the certificate.
  let f (u : Fin i.1) : Fin (d + i.1) → Bool :=
    Fin.addCases (if hu : u.val ∈ active i.2 then core ⟨u.val, hu⟩ else fun _ => false)
      (fun j => decide (u = j ∧ u.val ∉ active i.2))
  have left (u : Fin i.1) (hu : u.val ∈ active i.2) (j : Fin d) :
      f u (Fin.castAdd i.1 j) = core ⟨u.val, hu⟩ j := by simp [f, hu]
  have right (u : Fin i.1) (j : Fin i.1) :
      f u (Fin.natAdd d j) = decide (u = j ∧ u.val ∉ active i.2) := by simp [f]
  have inj : Injective f := by
    intro u v huv
    by_cases hu : u.val ∈ active i.2
    · by_cases hv : v.val ∈ active i.2
      · apply Fin.ext
        exact congrArg Subtype.val (hinj (funext fun j => by
          simpa only [left u hu, left v hv] using congrFun huv (Fin.castAdd i.1 j)))
      · have he := congrFun huv (Fin.natAdd d v)
        simp [right, hu, hv] at he
    · have he := congrFun huv (Fin.natAdd d u)
      have he' : decide (v = u ∧ v.val ∉ active i.2) = true := by
        simpa [right, hu] using he.symm
      exact (of_decide_eq_true he').1.symm
  have adj (u v : Fin i.1) (he : (u.val, v.val) ∈ i.2) :
      (SimpleGraph.hypercubeGraph (d + i.1)).Adj (f u) (f v) := by
    have hu := mem_active.mpr ⟨(u.val, v.val), he, Or.inl rfl⟩
    have hv := mem_active.mpr ⟨(u.val, v.val), he, Or.inr rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := h.2.2 _ he
    have hea : row ⟨u.val, hu⟩ = a := (h.2.1 _ (hmem ⟨u.val, hu⟩) _ ha).mp rfl
    have heb : row ⟨v.val, hv⟩ = b := (h.2.1 _ (hmem ⟨v.val, hv⟩) _ hb).mp rfl
    have hc : (SimpleGraph.hypercubeGraph d).Adj (core ⟨u.val, hu⟩) (core ⟨v.val, hv⟩) := by
      apply (adjacentRows_ofFn _ _).mp
      rwa [hof, hof, hea, heb]
    rw [SimpleGraph.hypercubeGraph_adj] at hc ⊢
    obtain ⟨j, hj, huniq⟩ := hc
    refine ⟨Fin.castAdd i.1 j, by simpa only [left u hu, left v hv] using hj, ?_⟩
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_)
    · exact congrArg (Fin.castAdd i.1) (huniq k (by simpa only [left u hu, left v hv] using hk))
    · simp [right, hu, hv] at hk
  refine ⟨d + i.1, ⟨⟨⟨f, ?_⟩, inj⟩⟩⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) at huv
  exact huv.2.elim (adj u v) (fun h => (adj v u h).symm)

private theorem complete {i : CubicalGraphRecognitionInstance} (hw : WellFormed i)
    (hf : CubicalGraphRecognitionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ 100 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨d, hd, f, hinj, hadj⟩ := sparseLabels i hw hf
  let row (v : ↥(active i.2)) : Row := (v.val, List.ofFn (f v))
  let rs := (active i.2).attach.toList.map row
  have hrows {r : Row} : r ∈ rs ↔ ∃ v, row v = r := by simp [rs]
  have hvalid : ValidCertificate i.2 d rs := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨v, rfl⟩ := hrows.mp hr
      simp [row]
    · intro r hr t ht
      obtain ⟨u, rfl⟩ := hrows.mp hr
      obtain ⟨v, rfl⟩ := hrows.mp ht
      change u.val = v.val ↔ List.ofFn (f u) = List.ofFn (f v)
      constructor
      · intro h
        rw [show u = v from Subtype.ext h]
      · intro h
        exact congrArg Subtype.val (hinj (List.ofFn_injective h))
    · intro e he
      let u : ↥(active i.2) := ⟨e.1, mem_active.mpr ⟨e, he, Or.inl rfl⟩⟩
      let v : ↥(active i.2) := ⟨e.2, mem_active.mpr ⟨e, he, Or.inr rfl⟩⟩
      exact ⟨(row u).2, (row v).2, hrows.mpr ⟨u, rfl⟩, hrows.mpr ⟨v, rfl⟩,
        (adjacentRows_ofFn _ _).mpr (hadj u v he)⟩
  set L := (bitEncode i).length with hL
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at hL
  have ha : (active i.2).card ≤ 2 * L :=
    (active_card i.2).trans (by have := PolyRaw.length_le_encode_list i.2; omega)
  have hdim : d ≤ 4 * L ^ 2 := by
    calc
      d ≤ (active i.2).card ^ 2 := hd
      _ ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left ha 2
      _ = _ := by ring
  have hnum : rs.length ≤ 2 * L := by simpa [rs] using ha
  have henc := PolyRaw.length_encode_list_le rs (2 * L + 1 + 3 * (4 * L ^ 2)) fun r hr => by
    obtain ⟨v, rfl⟩ := hrows.mp hr
    have := Nat.size_le_size (active_lt hw v.property).le
    simp only [row, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, List.length_ofFn]
    omega
  have hsize : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨(d, rs), check_iff.mpr ⟨hw, hvalid⟩, ?_⟩
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith [henc.trans (Nat.mul_le_mul_right _ hnum), Nat.zero_le (L ^ 3)]

/-- **CUBICAL GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cubicalGraphRecognition_mem_NP :
    cubicalGraphRecognitionDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod cn (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_list polyCanonical_bool))))
    (polyDecodable_prod dn (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_list polyDecodable_bool))))
    (P := fun i => WellFormed i ∧ CubicalGraphRecognitionFeasible i) (fun x => ?_) polyCheck
    (fun i c h => (check_iff.mp h).imp_right validCertificate_sound)
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · unfold cubicalGraphRecognitionDec
    cases bitDecode (α := CubicalGraphRecognitionInstance) x <;> simp
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.CubicalGraphRecognition
