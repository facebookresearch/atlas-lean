/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Resource constrained scheduling with precedence and zero-or-full demands belongs to NP

The certificate gives the row count `n` and a list of (task, slot) pairs. We check coverage
by asking for the predecessor of every positive task number in the list and of `n` itself.
There is no uniqueness check: any choice of one entry per task works, since we check all
pairs and triples. Two distinct tasks sharing a slot must include a zero demand, and no
third distinct task can share it. This avoids iterating up to the binary deadline.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

open ResourceConstrainedScheduling (Task req bound running)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := PrecedenceResourceSchedulingInstance
private abbrev Table := List (ℕ × ℕ)
private abbrev Cert := ℕ × Table

-- A Boolean test, so that instance search finds `Decidable (Valid i c)`.
private def shape (i : Inst) : Bool := decide <|
  i.1.1 = 2 ∧ i.1.2.1 = 1 ∧ i.1.2.2.1.length = 1 ∧ 0 < bound i.1 0 ∧
  0 < i.1.2.2.2.2 ∧ ∀ row ∈ i.1.2.2.2.1, row.length = 1 ∧
    (row.getD 0 0 = 0 ∨ row.getD 0 0 = bound i.1 0)

private abbrev Edges (n : ℕ) (es : Table) : Prop :=
  ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ ∀ q ∈ es, p.2 = q.1 → (p.1, q.2) ∈ es

private abbrev Covered (C : Table) (k : ℕ) : Prop := k = 0 ∨ ∃ p ∈ C, p.1 + 1 = k

private abbrev Compatible (i : Inst) (C : Table) (p q : ℕ × ℕ) : Prop :=
  ((p.1, q.1) ∈ i.2 → p.2 < q.2) ∧
  (p.2 = q.2 → p.1 ≠ q.1 →
    ((i.1.2.2.2.1.getD p.1 []).getD 0 0 = 0 ∨ (i.1.2.2.2.1.getD q.1 []).getD 0 0 = 0) ∧
    ∀ r ∈ C, r.2 = p.2 → r.1 = p.1 ∨ r.1 = q.1)

private abbrev Valid (i : Inst) (c : Cert) : Prop :=
  i.1.2.2.2.1.length = c.1 ∧ shape i ∧ Edges c.1 i.2 ∧ Covered c.2 c.1 ∧
  ∀ p ∈ c.2, p.1 < c.1 ∧ p.2 < i.1.2.2.2.2 ∧ Covered c.2 p.1 ∧
    ∀ q ∈ c.2, Compatible i c.2 p q

private theorem coverage {C : Table} (h : ∀ p ∈ C, Covered C p.1) {n : ℕ} (hn : Covered C n) :
    ∀ t < n, ∃ u, (t, u) ∈ C := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨j, u⟩, hp, hj⟩ := hn.resolve_left (Nat.succ_ne_zero _)
    change j + 1 = n + 1 at hj
    have := Nat.add_right_cancel hj
    subst j
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact ih (h _ hp) t hlt
    · exact ⟨u, hp⟩

private theorem shape_iff (i : Inst) : shape i ↔
    ResourceConstrainedScheduling.WellFormed i.1 ∧ i.1.1 = 2 ∧ i.1.2.1 = 1 ∧
    ∀ t : Task i.1, req i.1 t 0 = 0 ∨ req i.1 t 0 = bound i.1 0 := by
  obtain ⟨⟨m, r, B, rows, D⟩, es⟩ := i
  rw [shape, decide_eq_true_eq]
  simp only [ResourceConstrainedScheduling.WellFormed, bound, req,
    ResourceConstrainedScheduling.Task]
  constructor
  · rintro ⟨rfl, rfl, hb, hpos, hd, hr⟩
    refine ⟨⟨by decide, by decide, hb, ?_, ?_, hd⟩, rfl, rfl, ?_⟩
    · intro b h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
      have : k = 0 := by omega
      subst k
      rwa [List.getD_eq_getElem _ _ hk] at hpos
    · intro row h
      refine ⟨(hr row h).1, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      rcases (hr row h).2 with h0 | he <;> omega
    · intro t
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact (hr _ (List.getElem_mem t.isLt)).2
  · rintro ⟨⟨-, -, hb, hpos, hr, hd⟩, rfl, rfl, ht⟩
    refine ⟨rfl, rfl, hb, ?_, hd, fun row h => ⟨(hr row h).1, ?_⟩⟩
    · have h : 0 < B.length := by omega
      rw [List.getD_eq_getElem _ _ h]
      exact hpos _ (List.getElem_mem h)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      simpa only [List.getD_eq_getElem _ _ hj] using ht ⟨j, hj⟩

private theorem mem_slot {i : Inst} {σ : Task i.1 → ℕ} {t : Task i.1} {u : ℕ} :
    t ∈ running i.1 σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ PrecedenceFeasible i := by
  obtain ⟨n, C⟩ := c
  obtain ⟨hn, hs, he, hc, hp⟩ := h
  change i.1.2.2.2.1.length = n at hn
  subst n
  obtain ⟨hw, hm, hr, hreq⟩ := (shape_iff i).mp hs
  have hall : ∀ t : Task i.1, ∃ u, (t.val, u) ∈ C := fun t =>
    coverage (C := C) (fun p h => (hp p h).2.2.1) hc t t.isLt
  choose σ hσ using hall
  have pair (a b : Task i.1) := (hp _ (hσ a)).2.2.2 _ (hσ b)
  have prec (a b : Task i.1) (hab : Prec i a b) : σ a < σ b := (pair a b).1 hab
  have ord : IsStrictOrder (Task i.1) (Prec i) := {
    irrefl := fun a h => (Nat.lt_irrefl _) (prec a a h)
    trans := fun a b d hab hbd => (he (a.val, b.val) hab).2.2 (b.val, d.val) hbd rfl }
  refine ⟨⟨⟨hw, fun p h => ⟨(he p h).1, (he p h).2.1⟩, ord⟩, hm, hr, hreq⟩,
    σ, fun t => (hp _ (hσ t)).2.1, fun u => ?_, prec, fun u k hk => ?_⟩
  · rw [hm]
    by_contra! hcard
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hcard
    rw [mem_slot (i := i)] at ha hb hd
    have ht := (pair a b).2 (ha.trans hb.symm) (mt Fin.ext hab)
    rcases ht.2 _ (hσ d) (hd.trans ha.symm) with hda | hdb
    · exact had (Fin.ext hda.symm)
    · exact hbd (Fin.ext hdb.symm)
  · have : k = 0 := by omega
    subst k
    by_cases hx : ∃ a ∈ running i.1 σ u, req i.1 a 0 ≠ 0
    · obtain ⟨a, ha, hne⟩ := hx
      rw [Finset.sum_eq_single_of_mem a ha]
      · exact ((hreq a).resolve_left hne).le
      · intro b hb hba
        rw [mem_slot (i := i)] at ha hb
        exact ((pair a b).2 (ha.trans hb.symm) (mt Fin.ext (Ne.symm hba))).1.resolve_left hne
    · push Not at hx
      rw [Finset.sum_eq_zero hx]
      exact Nat.zero_le _

private def entries (i : Inst) (σ : Task i.1 → ℕ) : Table :=
  List.ofFn fun t : Task i.1 => (t.val, σ t)

private theorem complete {i : Inst} (hw : WellFormed i) {σ : Task i.1 → ℕ}
    (hd : ∀ t, σ t + 1 ≤ i.1.2.2.2.2) (hm : ∀ u, (running i.1 σ u).card ≤ i.1.1)
    (hp : ∀ t t', Prec i t t' → σ t + 1 ≤ σ t')
    (hb : ∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) :
    Valid i (i.1.2.2.2.1.length, entries i σ) := by
  obtain ⟨⟨hwf, hed, hord⟩, htwo, hone, hr⟩ := hw
  have cov (k : ℕ) (hk : k ≤ i.1.2.2.2.1.length) : Covered (entries i σ) k := by
    cases k with
    | zero => exact .inl rfl
    | succ k =>
      let t : Task i.1 := ⟨k, hk⟩
      exact .inr ⟨(k, σ t), List.mem_ofFn.mpr ⟨t, rfl⟩, rfl⟩
  refine ⟨rfl, (shape_iff i).mpr ⟨hwf, htwo, hone, hr⟩, ?_, cov _ le_rfl, ?_⟩
  · intro p h
    refine ⟨(hed p h).1, (hed p h).2, fun q hq hmid => ?_⟩
    let a : Task i.1 := ⟨p.1, (hed p h).1⟩
    let b : Task i.1 := ⟨p.2, (hed p h).2⟩
    let d : Task i.1 := ⟨q.2, (hed q hq).2⟩
    have hbd : Prec i b d := by change (p.2, q.2) ∈ i.2; rwa [hmid, Prod.mk.eta]
    exact hord.trans a b d h hbd
  · intro p h
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    refine ⟨a.isLt, hd a, cov _ a.isLt.le, fun q hq => ?_⟩
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨hp a b, fun heq hne => ?_⟩
    have hab : a ≠ b := fun h => hne (congrArg Fin.val h)
    have ha : a ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr rfl
    have hb' : b ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr heq.symm
    constructor
    · have hsub : ({a, b} : Finset _) ⊆ running i.1 σ (σ a) :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb'⟩
      have hsum := (Finset.sum_le_sum_of_subset hsub).trans (hb (σ a) 0 (by omega))
      rw [Finset.sum_pair hab] at hsum
      change req i.1 a 0 = 0 ∨ req i.1 b 0 = 0
      have := hr a
      have := hr b
      omega
    · intro r hrr he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hrr
      have hd' : d ∈ running i.1 σ (σ a) := (mem_slot (i := i)).mpr he
      by_contra! hbad
      have hlt := Finset.two_lt_card_iff.mpr ⟨a, b, d, ha, hb', hd', hab,
        fun e => hbad.1 (congrArg Fin.val e.symm), fun e => hbad.2 (congrArg Fin.val e.symm)⟩
      have := hm (σ a)
      omega

/-! ### Polynomial time on decoded values -/

private theorem polyRaw_valid : PolyRaw fun z : Inst × Cert => decide (Valid z.1 z.2) := by
  simp only [Valid, Edges, Covered, Compatible, shape, Bool.decide_eq_true, Bool.decide_and,
    Bool.decide_or, decide_implies, dite_eq_ite, List.decide_forall_mem, List.decide_exists_mem]
  simp only [bound, ne_eq, ite_not]
  fun_prop

/-! ### A quadratic witness -/

-- When `σ` meets the deadline, the certificate that `complete` builds from `σ` has encoded length
-- at most quadratic in the length of the canonical encoding of the instance.
private theorem short {i : Inst} {σ : Task i.1 → ℕ} (hd : ∀ t, σ t + 1 ≤ i.1.2.2.2.2) :
    (bitEncode (i.1.2.2.2.1.length, entries i σ)).length ≤ 6 * ((bitEncode i).length + 1) ^ 2 := by
  have hi : (bitEncode i.1.2.2.2.1).length + (bitEncode i.1.2.2.2.2).length ≤
      (bitEncode i).length := by
    simp only [PolyRaw.length_encode_prod]
    omega
  have hn := PolyRaw.length_le_encode_list i.1.2.2.2.1
  have hs : i.1.2.2.2.1.length.size ≤ i.1.2.2.2.1.length := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [← BinaryNatEncoding.length_bitEncode] at hs
  have he : (bitEncode (entries i σ)).length ≤ _ :=
    PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) fun p hp => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hp
      have ht := PolyRaw.length_encode_nat_mono t.isLt.le
      have hσ := PolyRaw.length_encode_nat_mono (Nat.le_of_succ_le (hd t))
      simp only [PolyRaw.length_encode_prod]
      omega
  rw [entries, List.length_ofFn] at he
  rw [PolyRaw.length_encode_prod]
  dsimp only [entries]
  nlinarith

/-- **RESOURCE CONSTRAINED SCHEDULING with an arbitrary partial order, `m = 2`, `r = 1` and every
requirement `0` or `B_1` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem resourceConstrainedSchedulingPrecedenceZeroOrBound_mem_NP :
    resourceConstrainedSchedulingPrecedenceZeroOrBoundDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct := polyCanonical_list (polyCanonical_prod cn cn)
  have dt := polyDecodable_list (polyDecodable_prod dn dn)
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cl
      (polyCanonical_prod (polyCanonical_list cl) cn)))) ct)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dl
      (polyDecodable_prod (polyDecodable_list dl) dn)))) dt)
    (polyCanonical_prod cn ct) (polyDecodable_prod dn dt)
    (P := fun i => WellFormed i ∧ PrecedenceFeasible i) (fun x => ?_) polyRaw_valid
    (fun i c h => sound (of_decide_eq_true h)) (6 * (Polynomial.X + 1) ^ 2) ?_
  · unfold resourceConstrainedSchedulingPrecedenceZeroOrBoundDec
    cases bitDecode (α := Inst) x <;> simp
  · rintro i ⟨hw, σ, hd, hm, hp, hb⟩
    exact ⟨_, decide_eq_true (complete hw hd hm hp hb), by simpa using short hd⟩

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
