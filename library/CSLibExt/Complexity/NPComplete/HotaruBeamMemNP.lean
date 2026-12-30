/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HotaruBeamDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# HOTARU BEAM belongs to NP

Each certificate row gives one firefly's target index, rank and beam. Every firefly but the
first must have a neighbour of smaller rank, so all reach the first. Conversely, distances to
the first give suitable ranks. The interior positions of a beam inject into the grid, whose
unary dimensions bound the length of the beam by a quadratic in the input length.

The verifier is composed from the shared polynomial-time tests on decoded data. Bounded
quantification and bend counting range over the positions of a list, never up to the value of a
binary clue. The verifier rejects decoding failures and compares decoded numbers, so it also
handles noncanonical binary payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HotaruBeam

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Decoded FrameLoop

private abbrev Bits := List Bool
private abbrev Point := ℕ × ℕ
private abbrev Cert := List (Point × List Point)

/-! ### Tests on decoded data

The shared readers and tests apply to every successful decoding. A raw polynomial-time map is
specified on canonical encodings, so its argument is canonicalized first. -/

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private theorem readRaw {f : Γ → α} {g : α → β} (hc : PolyCanonical α) (hf : Readable f)
    (hg : PolyRaw g) : Readable fun x => g (f x) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨C, hC, e⟩ := hc
  obtain ⟨G, hG, k⟩ := hg
  exact ⟨_, (((PolyRaw.of_bits hF).comp (.of_bits hC)).comp (.of_bits hG)).isPolyTime,
    fun s x hs => by rw [e _ _ (h s x hs), k, bitDecode_bitEncode]⟩

private theorem bit {f : Γ → Bool} (hf : Readable f) : Test fun x => f x = true := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, polyHead hF, fun s x hs => by rw [bool_eq_of_decode (h s x hs)]; rfl⟩

private theorem canonPoint : PolyCanonical Point :=
  polyCanonical_prod polyCanonical_nat polyCanonical_nat

private theorem canonFly : PolyCanonical Firefly :=
  polyCanonical_prod canonPoint (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_bool polyCanonical_nat))

private theorem range {l : Γ → List α} (hc : PolyCanonical α) (hl : Readable l) (k : ℕ) :
    Readable fun x => List.range ((l x).length - k) :=
  readRaw (g := fun l => List.range (l.length - k)) (polyCanonical_list hc) hl
    (by simp only [← List.length_drop]; fun_prop)

private theorem below {n : Γ → ℕ} {P : Γ → ℕ → Prop} (hn : Readable fun x => List.range (n x))
    (hp : Test fun z : Γ × ℕ => P z.1 z.2) : Test fun x => ∀ j < n x, P x j := by
  simpa only [List.mem_range] using Test.all hn hp

private theorem someBelow {n : Γ → ℕ} {P : Γ → ℕ → Prop}
    (hn : Readable fun x => List.range (n x)) (hp : Test fun z : Γ × ℕ => P z.1 z.2) :
    Test fun x => ∃ j < n x, P x j := by
  simpa only [List.mem_range] using Test.ex hn hp

private theorem same {u v : Γ → Point} (a : Readable u) (b : Readable v) :
    Test fun x => u x = v x := by
  simpa only [Prod.ext_iff] using (Test.eq a.fst b.fst).and (Test.eq a.snd b.snd)

private theorem stepTest {u v : Γ → Point} {d : Γ → ℕ} (a : Readable u) (b : Readable v)
    (c : Readable d) : Test fun x => IsStep (u x) (v x) (d x) := by
  have one : Readable fun _ : Γ => 1 := .const 1
  exact ((Test.eq c (.const 0)).and (same b ((a.fst.add one).pair a.snd))).or
    (((Test.eq c one).and (same b (a.fst.pair (a.snd.add one)))).or
    (((Test.eq c (.const 2)).and ((Test.eq (b.fst.add one) a.fst).and (Test.eq b.snd a.snd))).or
    ((Test.eq c (.const 3)).and ((Test.eq b.fst a.fst).and (Test.eq (b.snd.add one) a.snd)))))

private theorem adjacentTest {u v : Γ → Point} (a : Readable u) (b : Readable v) :
    Test fun x => Adjacent (u x) (v x) :=
  someBelow (.const (List.range 4)) (stepTest a.lift b.lift Readable.input.snd)

private theorem polyBends : PolyRaw bends := by
  unfold bends
  simp only [← List.length_drop, ne_eq, ← not_and_or, decide_not, Bool.decide_and]
  fun_prop

private theorem beamTest {i : Γ → HotaruBeamInstance} {f g : Γ → Firefly} {l : Γ → List Point}
    (a : Readable i) (b : Readable f) (c : Readable g) (d : Readable l) :
    Test fun x => BeamOK (i x) (f x) (g x) (l x) := by
  have canon := polyCanonical_prod canonPoint (polyCanonical_list canonPoint)
  have path : Readable fun x => (f x).1 :: l x :=
    readRaw (g := fun p => p.1 :: p.2) canon (b.fst.pair d) (by fun_prop)
  have last : Readable fun x => (l x).length - 1 :=
    readRaw (g := fun p => p.length - 1) (polyCanonical_list canonPoint) d (by fun_prop)
  have j {α : Type} [BitstringEncoding α] : Readable fun z : α × ℕ => z.2 := Readable.input.snd
  have chain : Test fun x => List.IsChain Adjacent ((f x).1 :: l x) := by
    have h : Test fun x => ∀ k < (l x).length,
        Adjacent (((f x).1 :: l x).getD k (0, 0)) ((l x).getD k (0, 0)) :=
      below (range canonPoint d 0) (adjacentTest (path.lift.get j (0, 0)) (d.lift.get j (0, 0)))
    simpa +contextual [List.isChain_iff_getElem, le_of_lt] using h
  have nonempty : Test fun x => l x ≠ [] := by
    simpa only [ne_eq, List.length_eq_zero_iff] using (Test.eq d.len (.const 0)).not
  refine nonempty.and ((stepTest b.fst (d.get (.const 0) (0, 0)) b.snd.fst).and (chain.and
    (.and ?_ (.and ?_ ((same (d.get last (0, 0)) c.fst).and (.and ?_ ?_))))))
  · exact Test.all d ((Test.lt Readable.input.snd.fst a.lift.fst.len).and
      (Test.lt Readable.input.snd.snd a.lift.snd.fst.len))
  · exact below (range canonPoint d 1) (Test.all a.lift.snd.snd
      (same (d.lift.lift.get j.lift (0, 0)) Readable.input.snd.fst).not)
  · exact (stepTest c.fst (path.get last (0, 0)) c.snd.fst).not
  · exact (bit b.snd.snd.fst).imp
      (Test.eq (readRaw (polyCanonical_list canonPoint) path polyBends) b.snd.snd.snd)

private theorem formedTest {i : Γ → HotaruBeamInstance} (a : Readable i) :
    Test fun x => WellFormed (i x) := by
  have h {l : Γ → List Bool} (hl : Readable l) : Test fun x => ∀ b ∈ l x, b = true :=
    Test.all hl (bit Readable.input.snd)
  have f : Readable fun z : Γ × Firefly => z.2 := Readable.input.snd
  refine (h a.fst).and ((h a.snd.fst).and (.and ?_ ?_))
  · exact Test.all a.snd.snd ((Test.lt f.fst.fst a.lift.fst.len).and
      ((Test.lt f.fst.snd a.lift.snd.fst.len).and ((Test.lt f.snd.fst (.const 4)).and
        (by simpa using (bit f.snd.snd.fst).not.imp (Test.eq f.snd.snd.snd (.const 0))))))
  · simpa [List.dedup_eq_self] using bit (readRaw (g := fun l : List Firefly =>
      decide ((l.map fun F => F.1).dedup = l.map fun F => F.1)) (polyCanonical_list canonFly)
      a.snd.snd (by fun_prop))

/-! ### The certificate predicate -/

private def row (c : Cert) (f : ℕ) := c.getD f ((0, 0), [])

private def Pass (i : HotaruBeamInstance) (c : Cert) : Prop :=
  WellFormed i ∧ 0 < i.2.2.length ∧
  (∀ f < i.2.2.length, (row c f).1.1 < i.2.2.length ∧
    BeamOK i (i.2.2.getD f default) (i.2.2.getD (row c f).1.1 default) (row c f).2) ∧
  (∀ f < i.2.2.length, ∀ g < i.2.2.length,
    ∀ j < (row c f).2.length - 1, ∀ k < (row c g).2.length - 1,
      (row c f).2.getD j (0, 0) = (row c g).2.getD k (0, 0) → f = g ∧ j = k) ∧
  (∀ f < i.2.2.length, f = 0 ∨ ∃ g < i.2.2.length,
    (row c g).1.2 < (row c f).1.2 ∧ ((row c f).1.1 = g ∨ (row c g).1.1 = f))

private theorem passTest : Test fun q : HotaruBeamInstance × Cert => Pass q.1 q.2 := by
  have flies : Readable fun q : HotaruBeamInstance × Cert => q.1.2.2 := Readable.input.fst.snd.snd
  have j {α : Type} [BitstringEncoding α] : Readable fun z : α × ℕ => z.2 := Readable.input.snd
  have x : Readable fun z : (HotaruBeamInstance × Cert) × ℕ => row z.1.2 z.2 :=
    Readable.input.fst.snd.get j ((0, 0), [])
  have y : Readable fun z : ((HotaruBeamInstance × Cert) × ℕ) × ℕ => row z.1.1.2 z.2 :=
    Readable.input.fst.fst.snd.get j ((0, 0), [])
  have n : Readable fun q : HotaruBeamInstance × Cert => List.range q.1.2.2.length :=
    range canonFly flies 0
  refine (formedTest Readable.input.fst).and
    ((Test.lt (.const 0) flies.len).and (.and ?_ (.and ?_ ?_)))
  · exact below n ((Test.lt x.fst.fst flies.lift.len).and (beamTest Readable.input.fst.fst
      (flies.lift.get j default) (flies.lift.get x.fst.fst default) x.snd))
  · exact below n (below n.lift (below (range canonPoint x.lift.snd 1)
      (below (range canonPoint y.lift.snd 1)
        ((same (x.lift.lift.lift.snd.get j.lift (0, 0)) (y.lift.lift.snd.get j (0, 0))).imp
          ((Test.eq j.lift.lift.lift j.lift.lift).and (Test.eq j.lift j))))))
  · exact below n ((Test.eq j (.const 0)).or (someBelow n.lift
      ((Test.lt y.fst.snd x.lift.fst.snd).and
        ((Test.eq x.lift.fst.fst j).or (Test.eq y.fst.fst j.lift)))))

private theorem sound {i : HotaruBeamInstance} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ HotaruBeamFeasible i := by
  obtain ⟨hw, hn, hb, hs, hr⟩ := h
  let t (f : Fin i.2.2.length) : Fin i.2.2.length := ⟨(row c f).1.1, (hb f f.isLt).1⟩
  refine ⟨hw, fun f => (row c f).2, t, fun f => ?_, fun f g j hj k hk e => ?_, ?_⟩
  · have ok := (hb f f.isLt).2
    rw [List.getD_eq_getElem _ _ f.isLt, List.getD_eq_getElem _ _ (hb f f.isLt).1] at ok
    exact ok
  · obtain ⟨e₁, e₂⟩ := hs f f.isLt g g.isLt j hj k hk e
    exact ⟨Fin.ext e₁, e₂⟩
  · let G := SimpleGraph.fromRel fun f g => t f = g
    let root : Fin i.2.2.length := ⟨0, hn⟩
    have reach (f : Fin i.2.2.length) : G.Reachable f root := by
      induction f using (measure fun u : Fin i.2.2.length => (row c u).1.2).wf.induction with
      | h f ih =>
        rcases hr f f.isLt with e | ⟨g, hg, lt, edge⟩
        · exact (Fin.ext e : f = root) ▸ SimpleGraph.Reachable.refl _
        · let v : Fin i.2.2.length := ⟨g, hg⟩
          have adj : G.Adj f v := by
            refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, edge.imp Fin.ext Fin.ext⟩
            intro e
            exact (ne_of_lt lt) (congrArg (fun u : Fin i.2.2.length => (row c u).1.2) e.symm)
          exact adj.reachable.trans (ih v lt)
    let _ : Nonempty (Fin i.2.2.length) := ⟨root⟩
    exact ⟨fun f g => (reach f).trans (reach g).symm⟩

/-! ### A short certificate for every solution -/

private def rowBound (n : ℕ) := 12 * n + 7 + 2 * ((n * n + 1) * (6 * n + 3))

private theorem short (c : Cert) (n : ℕ)
    (h : ∀ r ∈ c, r.1.1 < n ∧ r.1.2 < n ∧ r.2.length ≤ n * n + 1 ∧
      ∀ q ∈ r.2, q.1 < n ∧ q.2 < n) :
    (bitEncode c).length ≤ c.length * rowBound n := by
  have num {k : ℕ} (hk : k < n) : (bitEncode k).length ≤ n :=
    (BinaryNatEncoding.length_encodeNat k).trans_le (Nat.size_le.mpr (hk.trans Nat.lt_two_pow_self))
  refine (list_bound (a := pairSize (pairSize n n) (listSize (n * n + 1) (pairSize n n))) le_rfl
    fun r hr => ?_).trans_eq ?_
  · obtain ⟨ht, hr, hl, hq⟩ := h r hr
    exact pair_bound (pair_bound (num ht) (num hr))
      (list_bound hl fun q hm => pair_bound (num (hq q hm).1) (num (hq q hm).2))
  · simp only [listSize, pairSize, rowBound]
    ring

private theorem beam_bound (n : ℕ) (l : List Point) (hq : ∀ q ∈ l, q.1 < n ∧ q.2 < n)
    (h : ∀ j < l.length - 1, ∀ k < l.length - 1, l.getD j (0, 0) = l.getD k (0, 0) → j = k) :
    l.length ≤ n * n + 1 := by
  let q (j : Fin (l.length - 1)) := l.getD j (0, 0)
  have bounds (j : Fin (l.length - 1)) : (q j).1 < n ∧ (q j).2 < n := by
    apply hq
    unfold q
    rw [List.getD_eq_getElem _ _ (show j.val < l.length by omega)]
    exact List.getElem_mem _
  let pos (j : Fin (l.length - 1)) : Fin n × Fin n :=
    (⟨_, (bounds j).1⟩, ⟨_, (bounds j).2⟩)
  have hinj : Function.Injective pos := by
    intro j k e
    apply Fin.ext
    apply h j j.isLt k k.isLt
    exact congrArg (fun p : Fin n × Fin n => (p.1.val, p.2.val)) e
  have := Fintype.card_le_of_injective pos hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  omega

private theorem complete {x : Bits} {i : HotaruBeamInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : HotaruBeamFeasible i) :
    ∃ c, Pass i c ∧ (bitEncode c).length ≤ x.length * rowBound x.length := by
  obtain ⟨beam, t, hb, hs, hc⟩ := hf
  let G := SimpleGraph.fromRel fun f g => t f = g
  obtain ⟨v⟩ := hc.nonempty
  have hn := Nat.zero_lt_of_lt v.isLt
  let root : Fin i.2.2.length := ⟨0, hn⟩
  let entry (f : Fin i.2.2.length) := (((t f).val, G.dist f root), beam f)
  let c := List.ofFn entry
  have row_eq (j : ℕ) (hj : j < i.2.2.length) : row c j = entry ⟨j, hj⟩ := by
    rw [row, List.getD_eq_getElem _ _ (show j < c.length by simpa [c] using hj)]
    exact List.getElem_ofFn _
  refine ⟨c, ⟨hw, hn, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    let f : Fin i.2.2.length := ⟨j, hj⟩
    rw [row_eq j hj, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (t f).isLt]
    exact ⟨(t f).isLt, hb f⟩
  · intro j hj k hk
    rw [row_eq j hj, row_eq k hk]
    intro a ha b hb e
    obtain ⟨eq, rfl⟩ := hs ⟨j, hj⟩ ⟨k, hk⟩ a ha b hb e
    exact ⟨congrArg Fin.val eq, rfl⟩
  · intro j hj
    by_cases he : j = 0
    · exact .inl he
    let f : Fin i.2.2.length := ⟨j, hj⟩
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist f root
    have pos : 0 < p.length := hp.symm ▸ hc.pos_dist_of_ne (fun e => he (congrArg Fin.val e))
    have adj := p.adj_snd (SimpleGraph.Walk.not_nil_iff_lt_length.mpr pos)
    refine .inr ⟨p.snd, p.snd.isLt, ?_⟩
    rw [row_eq j hj, row_eq p.snd p.snd.isLt]
    refine ⟨?_, ((SimpleGraph.fromRel_adj _ _ _).mp adj).2.imp
      (congrArg Fin.val) (congrArg Fin.val)⟩
    change G.dist p.snd root < G.dist f root
    apply lt_of_le_of_lt (G.dist_le p.tail)
    rw [SimpleGraph.Walk.length_tail, ← hp]
    omega
  · have hn' : i.2.2.length ≤ x.length := by
      obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
      exact (decoded_snd_list_length_le hr).trans (by simp)
    apply le_trans (short c x.length ?_) (Nat.mul_le_mul_right _ (by simpa [c] using hn'))
    intro r hr
    obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist f root
    have hd : G.dist f root < i.2.2.length := by
      simpa only [Fintype.card_fin, hp] using (p.isPath_of_length_eq_dist hp).length_lt
    have grid (q : Point) (hq : q ∈ beam f) : q.1 < x.length ∧ q.2 < x.length := by
      obtain ⟨h₁, h₂⟩ := (hb f).2.2.2.1 q hq
      exact ⟨h₁.trans_le (decoded_fst_list_length_le hx),
        h₂.trans_le (decoded_middle_list_length_le hx)⟩
    exact ⟨(t f).isLt.trans_le hn', hd.trans_le hn',
      beam_bound _ _ grid (fun j hj k hk e => (hs f f j hj k hk e).2), grid⟩

/-! ### The verifier on bit strings

It accepts exactly the pairs that decode to an instance and a certificate passing the check. -/

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  decide (∃ i c, bitDecode q.1 = some i ∧ bitDecode q.2 = some c ∧ Pass i c)

private theorem verify_iff {x w : Bits} {i : HotaruBeamInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = true ↔ Pass i c := by
  simp [verify, hx, hw]

private theorem polyVerify : IsPolyTime verify := by
  have point := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have fly := polyDecodable_prod point (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have bits := polyDecodable_list polyDecodable_bool
  obtain ⟨V, hV, h⟩ := passTest.verifier
    (polyDecodable_prod bits (polyDecodable_prod bits (polyDecodable_list fly)))
    (polyDecodable_list (polyDecodable_prod point (polyDecodable_list point)))
  rwa [show verify = V from funext fun ⟨x, w⟩ => by rw [Bool.eq_iff_iff, h]; simp [verify]]

open Polynomial in
/-- **HOTARU BEAM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem hotaruBeam_mem_NP :
    hotaruBeamDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨X * (C 12 * X + C 7 + C 2 * ((X * X + 1) * (C 6 * X + C 3))),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HotaruBeamInstance) x with
  | none => simp [hotaruBeamDec, hx, verify]
  | some i =>
    simp only [hotaruBeamDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa [rowBound] using hl,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.HotaruBeam
