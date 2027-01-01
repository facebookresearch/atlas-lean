/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# NP membership for unit-time multipurpose open shops with out-tree precedence

The certificate lists operations and a pool of indices. The pool contains both list lengths
and is closed under predecessors, so bounded searches cover the full job-by-stage rectangle.
We need not enumerate the machines. Each operation also supplies two sums witnessing its
lateness test. The positive parts of the due date and bound already bound the binary sizes
of the sums and the starting time; no schedule compression is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)
open MultipurposeFlowShopOutTreeLateness
  (MultipurposeFlowShopOutTreeLatenessInstance Job Stage ImmediatePredecessor WellFormed
    dueDate bound)

/-! ### Checks on decoded data

`Each` uses a pool validated by `Pool` to quantify over the indices of a list. In `Valid`,
transitivity is checked on the relation as listed, not on its transitive closure. `Local`
checks the strict inequality `start + d⁻ + K⁻ < d⁺ + K⁺` for one unit operation. `Compatible`
checks job and machine conflicts and precedence across operations. Extra or repeated rows
are harmless: `Covers` lets us select one row for each required operation, and all of the
local and pairwise constraints still hold after selection.
-/

private abbrev Inst := MultipurposeFlowShopOutTreeLatenessInstance
private abbrev Pair := ℕ × ℕ
-- (job, stage), (start, machine), (left sum, right sum)
private abbrev Row := Pair × Pair × Pair
private abbrev Cert := List ℕ × List Row

private def Pool (i : Inst) (p : List ℕ) : Prop :=
  (∃ j ∈ p, i.2.2.1.length = j) ∧ (∃ s ∈ p, i.2.1.length = s) ∧
    ∀ t ∈ p, 0 < t → ∃ u ∈ p, u + 1 + 0 = t

private def Each {α : Type} (p : List ℕ) (l : List α) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ p, j < l.length → P j

private def Edge (i : Inst) (a b : ℕ) : Prop := (a, b) ∈ i.2.2.2.1

private def Parent (i : Inst) (p : List ℕ) (a b : ℕ) : Prop :=
  Edge i a b ∧ Each p i.2.2.1 fun c => ¬ (Edge i a c ∧ Edge i c b)

private def Valid (i : Inst) (p : List ℕ) : Prop :=
  0 < i.2.1.length ∧ (∀ l ∈ i.2.1, ∀ m ∈ l, m < i.1) ∧
  (Each p i.2.1 fun s => Each p i.2.1 fun t =>
    (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t) ∧
  0 < i.2.2.1.length ∧ (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  (Each p i.2.2.1 fun j => ¬ Edge i j j) ∧
  (Each p i.2.2.1 fun j => Each p i.2.2.1 fun k => Each p i.2.2.1 fun l =>
    Edge i j k → Edge i k l → Edge i j l) ∧
  (Each p i.2.2.1 fun k => Each p i.2.2.1 fun a => Each p i.2.2.1 fun b =>
    Parent i p a k → Parent i p b k → a = b)

private def Covers (i : Inst) (c : Cert) : Prop :=
  Each c.1 i.2.2.1 fun j => Each c.1 i.2.1 fun s => ∃ e ∈ c.2, e.1.1 = j ∧ e.1.2 = s

private def Local (i : Inst) (e : Row) : Prop :=
  e.2.1.2 ∈ i.2.1.getD e.1.2 [] ∧
    e.2.1.1 + (i.2.2.1.getD e.1.1 (0, 0)).2 + i.2.2.2.2.2 = e.2.2.1 ∧
    (i.2.2.1.getD e.1.1 (0, 0)).1 + i.2.2.2.2.1 + 0 = e.2.2.2 ∧ e.2.2.1 < e.2.2.2

private def Compatible (i : Inst) (e f : Row) : Prop :=
  (e.2.1.1 = f.2.1.1 → (e.1.1 = f.1.1 → e.1.2 = f.1.2) ∧
    (e.2.1.2 = f.2.1.2 → e.1.1 = f.1.1 ∧ e.1.2 = f.1.2)) ∧
    (Edge i e.1.1 f.1.1 → e.2.1.1 < f.2.1.1)

private def Check (i : Inst) (c : Cert) : Prop :=
  Pool i c.1 ∧ Valid i c.1 ∧ Covers i c ∧ (∀ e ∈ c.2, Local i e) ∧
    ∀ e ∈ c.2, ∀ f ∈ c.2, Compatible i e f

local macro "fields" : tactic => `(tactic|
  repeat' first
    | apply Test.and | apply Test.not | apply Test.imp | apply Test.all | apply Test.ex
    | apply DecodedInputTests.Checks.edge | apply Test.mem
    | apply Test.lt | apply Test.eq | apply Readable.input | apply Readable.fst
    | apply Readable.snd | apply Readable.get | apply Readable.len | apply Readable.add
    | apply Readable.const)

private theorem poolTest : Test (fun x : Inst × Cert => Pool x.1 x.2.1) := by
  unfold Pool
  fields

private theorem coversTest : Test (fun x : Inst × Cert => Covers x.1 x.2) := by
  unfold Covers Each
  fields

private theorem validTest : Test (fun x : Inst × Cert => Valid x.1 x.2.1) := by
  simp only [Valid, Parent, Each, Edge, Finset.Subset.antisymm_iff, Finset.subset_iff,
    List.mem_toFinset]
  fields

private theorem checkTest : Test (fun x : Inst × Cert => Check x.1 x.2) := by
  refine poolTest.and (validTest.and (coversTest.and (Test.and ?_ ?_)))
  · unfold Local
    fields
  · unfold Compatible Edge
    fields

/-! ### Soundness of the index and operation checks -/

private theorem each_iff {i : Inst} {p : List ℕ} (hp : Pool i p) {α : Type} {l : List α}
    (hl : ∃ t ∈ p, l.length = t) (P : ℕ → Prop) : Each p l P ↔ ∀ j : Fin l.length, P j := by
  obtain ⟨t, ht, rfl⟩ := hl
  have down : ∀ n ∈ p, ∀ k ≤ n, k ∈ p := by
    intro n
    induction n with
    | zero => intro h k hk; rwa [Nat.eq_zero_of_le_zero hk]
    | succ n ih =>
      intro h k hk
      obtain ⟨u, hu, he⟩ := hp.2.2 _ h (Nat.succ_pos _)
      by_cases e : k = n + 1
      · rwa [e]
      · exact ih (by rwa [show n = u by omega]) k (by omega)
  exact ⟨fun h j => h _ (down _ ht _ j.isLt.le) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

private theorem getD_fin {α : Type} (l : List α) (j : Fin l.length) (d : α) :
    l.getD j.val d = l.get j := by simp [List.getD, j.isLt]

private theorem valid_iff {i : Inst} {p : List ℕ} (hp : Pool i p) : Valid i p ↔ WellFormed i := by
  have distinct : (∀ s t : Stage i, (i.2.1.get s).toFinset = (i.2.1.get t).toFinset →
      s.val = t.val) ↔ (i.2.1.map List.toFinset).Nodup := by
    simp [List.nodup_iff_injective_getElem, Function.Injective, Fin.forall_iff, Fin.ext_iff]
  simp only [Valid, Parent, each_iff hp hp.1, each_iff hp hp.2.1, getD_fin, distinct,
    List.length_pos_iff, WellFormed, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed,
    MultipurposeFlowShopPrecedenceMakespan.PrecedenceWellFormed, ImmediatePredecessor, Prec, Edge,
    Fin.ext_iff]
  constructor
  · rintro ⟨a, b, c, d, e, ir, tr, h⟩
    exact ⟨⟨a, b, c⟩, d, ⟨e, { irrefl := ir, trans := tr }⟩, h⟩
  · rintro ⟨⟨a, b, c⟩, d, ⟨e, ho⟩, h⟩
    exact ⟨a, b, c, d, e, ho.irrefl, ho.trans, h⟩

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  simp [Nat.Ico_succ_singleton]

private theorem sound {i : Inst} {c : Cert} (hc : Check i c) :
    WellFormed i ∧ MultipurposeOpenShopOutTreeLatenessFeasible i := by
  obtain ⟨hp, hv, cover, loc, pairs⟩ := hc
  have hw := (valid_iff hp).mp hv
  simp only [Covers, each_iff hp hp.1, each_iff hp hp.2.1] at cover
  choose e he hj hs using cover
  have row (j : Job i) (s : Stage i) := loc _ (he j s)
  simp only [Local, hj, hs, getD_fin] at row
  let σ (j : Job i) (s : Stage i) := (e j s).2.1.1
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨(e j s).2.1.2, hw.1.2.1 _ (List.get_mem _ _) _ (row j s).1⟩
  have together (j k : Job i) (s t : Stage i) := pairs _ (he j s) _ (he k t)
  simp only [Compatible, hj, hs] at together
  refine ⟨hw, σ, a, ⟨⟨fun j s => (row j s).1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s t hst
    rw [unit_disjoint]
    exact fun h => hst (Fin.ext (((together j j s t).1 h).1 rfl))
  · intro j s k t hne hm
    rw [unit_disjoint]
    intro h
    obtain ⟨h₁, h₂⟩ := ((together j k s t).1 h).2 (congrArg Fin.val hm)
    exact hne (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · intro j k h t
    exact Finset.sup_le fun s _ => (together j k s t).2 h
  · intro j
    have aux (s : Stage i) : σ j s + 1 ≤ (dueDate i j + bound i).toNat := by
      obtain ⟨_, h₁, h₂, h₃⟩ := row j s
      unfold σ dueDate bound
      omega
    have hle : completionTime (fun _ _ => 1) σ j ≤ (dueDate i j + bound i).toNat :=
      Finset.sup_le fun s _ => aux s
    have hs₀ := aux ⟨0, List.length_pos_iff.mpr hw.1.1⟩
    omega

/-! ### A certificate from a feasible schedule -/

private def entry (i : Inst) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (q : Job i × Stage i) : Row :=
  let d := i.2.2.1.get q.1
  ((q.1, q.2), (σ q.1 q.2, a q.1 q.2),
    (σ q.1 q.2 + d.2 + i.2.2.2.2.2, d.1 + i.2.2.2.2.1))

private noncomputable def certificate (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin i.1) : Cert :=
  (List.range (max i.2.2.1.length i.2.1.length + 1), Finset.univ.toList.map (entry i σ a))

private theorem complete {i : Inst} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (hs : MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopPrecedenceSchedule
      i.1 i.2.1 i.2.2.2.1 σ a)
    (hl : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i) :
    Check i (certificate i σ a) := by
  have hp : Pool i (certificate i σ a).1 := by
    simp only [Pool, certificate, List.mem_range]
    refine ⟨⟨_, Nat.lt_succ_of_le (le_max_left _ _), rfl⟩,
      ⟨_, Nat.lt_succ_of_le (le_max_right _ _), rfl⟩, fun t ht h => ⟨t - 1, by omega, by omega⟩⟩
  have le (j : Job i) (s : Stage i) : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  refine ⟨hp, (valid_iff hp).mpr hw, ?_, ?_, ?_⟩
  · simp only [Covers, each_iff hp hp.1, each_iff hp hp.2.1]
    intro j s
    exact ⟨entry i σ a (j, s), List.mem_map_of_mem (by simp), rfl, rfl⟩
  · intro e he
    obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [Local, entry, getD_fin, Nat.add_zero]
    have h := hl j
    unfold dueDate bound at h
    have := le j s
    exact ⟨hs.1.1 j s, trivial, trivial, by omega⟩
  · intro e he f hf
    obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨k, t⟩, _, rfl⟩ := List.mem_map.mp hf
    simp only [Compatible, entry]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => (le j s).trans (hs.2 j k h t)⟩
    · intro hj
      have ej := Fin.ext hj
      subst k
      by_contra hn
      exact (unit_disjoint _ _).mp (hs.1.2.1 j s t (fun h => hn (congrArg Fin.val h))) h
    · intro hm
      by_contra hn
      have ne : (j, s) ≠ (k, t) := by
        rintro h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact hn ⟨rfl, rfl⟩
      exact (unit_disjoint _ _).mp (hs.1.2.2 j s k t ne (Fin.ext hm)) h

/-! ### Bit length of the certificate -/

private theorem size_first {α : Type} [BitstringEncoding α] {x : List Bool} {n : ℕ} {a : α}
    (h : bitDecode x = some (n, a)) : n.size ≤ x.length := by
  obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts h
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat p = n from Option.some.inj hp] at hs
  rw [List.length_append, length_delimit]
  omega

private theorem input_bounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.1.size ≤ x.length ∧
      ∀ j : Job i, ((i.2.2.1.get j).1 + i.2.2.2.2.1).size ≤ x.length + 1 := by
  have hm := size_first hx
  obtain ⟨m, r, rfl, _, hr⟩ := decoded_pair_parts hx
  have hs := decoded_fst_list_length_le hr
  obtain ⟨s, u, rfl, _, hu⟩ := decoded_pair_parts hr
  have hj := decoded_fst_list_length_le hu
  obtain ⟨d, v, rfl, hd, hv⟩ := decoded_pair_parts hu
  obtain ⟨e, k, rfl, _, hk⟩ := decoded_pair_parts hv
  have hb := size_first hk
  simp only [List.length_append, length_delimit] at *
  refine ⟨hj.trans (by omega), hs.trans (by omega), hm, fun j => ?_⟩
  have hsum := sum_le_of_decode (fun p : Pair => p.1.size) (fun _ _ h => size_first h) hd
  have hle : (i.2.2.1.get j).1.size ≤ (i.2.2.1.map fun p => p.1.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))
  apply Nat.size_le.mpr
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add (Nat.size_le.mp (hle.trans (hsum.trans (by omega))))
    (Nat.size_le.mp (hb.trans (by omega)))

private theorem row_length {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1} (q : Job i × Stage i)
    (h : Local i (entry i σ a q)) :
    (bitEncode (entry i σ a q)).length ≤ 15 * (x.length + 1) + 7 := by
  obtain ⟨hn, hr, hm, hd⟩ := input_bounds hx
  have hj := (size_le_self _).trans (q.1.isLt.trans_le hn).le
  have hs := (size_le_self _).trans (q.2.isLt.trans_le hr).le
  have ha := (Nat.size_le_size (a q.1 q.2).isLt.le).trans hm
  have hl := (Nat.size_le_size h.2.2.2.le).trans (hd q.1)
  have ht := (Nat.size_le_size (show σ q.1 q.2 ≤ (entry i σ a q).2.2.1 by
    simp only [entry]; omega)).trans hl
  specialize hd q.1
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, entry] at hl ⊢
  omega

private theorem certificate_length {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1}
    (hc : Check i (certificate i σ a)) :
    (bitEncode (certificate i σ a)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hr, _, _⟩ := input_bounds hx
  let c := certificate i σ a
  have hp : c.1.length ≤ x.length + 1 := by simp [c, certificate, hn, hr]
  have hpool := bounded_nat_list_encode_length_le c.1 (x.length + 1) hp
    (fun _ h => (List.mem_range.mp h).trans_le (Nat.succ_le_succ (max_le hn hr)))
  have hrows := length_bitEncode_list_le (l := c.2) (m := 15 * (x.length + 1) + 7) (fun e he => by
    have hl := hc.2.2.2.1 e he
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
    exact row_length hx q hl)
  have hcount : c.2.length ≤ x.length * x.length := by
    simpa [c, certificate, Job, Stage] using Nat.mul_le_mul hn hr
  have hle := hrows.trans (Nat.mul_le_mul_right _ hcount)
  rw [length_bitEncode_prod]
  change 2 * (bitEncode c.1).length + 1 + (bitEncode c.2).length ≤ _
  ring_nf at hpool hle ⊢
  omega

/-! ### Verification on arbitrary bitstrings -/

/-- **`OMPM|outtree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopOutTreeLateness_mem_NP :
    multipurposeOpenShopOutTreeLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable Inst := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
      (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod (polyDecodable_list hp) hp)))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp)))
  refine DecodedInputTests.mem_NP_of_checks (check := Check)
    (good := fun i => WellFormed i ∧ MultipurposeOpenShopOutTreeLatenessFeasible i)
    hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkTest (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [multipurposeOpenShopOutTreeLatenessDec, hx]
  · rintro x i hx ⟨hw, σ, a, hs, hl⟩
    have hcheck := complete hw hs hl
    exact ⟨_, hcheck, by simpa using certificate_length hx hcheck⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
