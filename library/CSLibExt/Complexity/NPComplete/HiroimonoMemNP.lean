/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HiroimonoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# HIROIMONO belongs to NP

The certificate labels each pickup with its time, starting at zero. To compare signed
coordinates given as differences `p - q`, translate the entire grid by a common offset `d`.
For each coordinate the certificate supplies a natural `u` and a common sum `s`; the checks
`u + q = s` and `p + d = s` identify `u - d` with the input coordinate. All remaining
geometric tests use only comparisons of the translated coordinates.

The time labels must include the last time and be closed under predecessors down to zero.
Different times must represent different stones. Thus taking one representative per time
already gives a permutation of the input. Triples of entries suffice to check both the
stones passed over and the prohibition on reversing direction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DecodedInputTests
open Decoded (Readable)

/-! ### The time-labelled pickups -/

private abbrev PointCode := (ℕ × ℕ) × (ℕ × ℕ)

-- The pickup time, the translated coordinates, and the two common sums.
private abbrev Entry := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

-- The number of stones, the translation, and the table of pickups.
private abbrev Certificate := ℕ × ℕ × List Entry

private def pos (d : ℕ) (a : Entry) : ℤ × ℤ :=
  ((a.2.1.1 : ℤ) - d, (a.2.1.2 : ℤ) - d)

private def Matches (d : ℕ) (a : Entry) (p : PointCode) : Prop :=
  p.1.1 + d = a.2.2.1 ∧ a.2.1.1 + p.1.2 = a.2.2.1 ∧
  p.2.1 + d = a.2.2.2 ∧ a.2.1.2 + p.2.2 = a.2.2.2

private def Moves (d : ℕ) (L : List Entry) (a b : Entry) : Prop :=
  (pos d a = pos d b → a.1 = b.1) ∧
  (a.1 + 1 = b.1 →
    ((pos d a).1 = (pos d b).1 ∨ (pos d a).2 = (pos d b).2) ∧
    ∀ c ∈ L, (StrictlyBetween (pos d a) (pos d b) (pos d c) → c.1 < a.1) ∧
      (c.1 + 1 = a.1 → direction (pos d c) (pos d a) ≠ -direction (pos d a) (pos d b)))

private def Check (i : HiroimonoInstance) (n d : ℕ) (L : List Entry) : Prop :=
  i.length = n ∧ (∃ a ∈ L, a.1 + 1 = n) ∧
    ∀ a ∈ L, (a.1 = 0 ∨ ∃ c ∈ L, c.1 + 1 = a.1) ∧
      (∃ p ∈ i, Matches d a p) ∧ ∀ b ∈ L, Moves d L a b

-- Opposite consecutive displacements have equal signs when both are directed into the
-- middle point. This includes a zero displacement along one axis.
private theorem sign_iff (x y z : ℤ) :
    (y - x).sign = -(z - y).sign ↔
      (x < y ∧ z < y) ∨ (y < x ∧ y < z) ∨ (x = y ∧ z = y) := by
  rcases lt_trichotomy x y with h | h | h <;> rcases lt_trichotomy z y with k | k | k <;>
    simp [h, k, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg] <;> omega

section

variable {α : Type} [BitstringEncoding α] {d : α → ℕ} {a b c : α → Entry}

private theorem testMatches {p : α → PointCode} (hd : Reads d) (ha : Reads a) (hp : Reads p) :
    Checks (fun x => Matches (d x) (a x) (p x)) := by
  unfold Matches
  apply Checks.and (Checks.eq (Readable.add hp.fst.fst hd) ha.snd.snd.fst)
  apply Checks.and (Checks.eq (Readable.add ha.snd.fst.fst hp.fst.snd) ha.snd.snd.fst)
  apply Checks.and (Checks.eq (Readable.add hp.snd.fst hd) ha.snd.snd.snd)
  exact Checks.eq (Readable.add ha.snd.fst.snd hp.snd.snd) ha.snd.snd.snd

private theorem testBetween (d : α → ℕ) (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Checks (fun x => StrictlyBetween (pos (d x) (a x)) (pos (d x) (b x)) (pos (d x) (c x))) := by
  have axis {f g k : α → ℕ} (hf : Reads f) (hg : Reads g) (hk : Reads k) :=
    ((Checks.lt hf hk).or (Checks.lt hg hk)).and ((Checks.lt hk hf).or (Checks.lt hk hg))
  have X := ha.snd.fst.fst
  have Y := ha.snd.fst.snd
  have U := hb.snd.fst.fst
  have V := hb.snd.fst.snd
  have S := hc.snd.fst.fst
  have T := hc.snd.fst.snd
  simpa [StrictlyBetween, pos, min_lt_iff, lt_max_iff] using
    ((Checks.eq X U).and ((Checks.eq S X).and (axis Y V T))).or
      ((Checks.eq Y V).and ((Checks.eq T Y).and (axis X U S)))

private theorem testReverse (d : α → ℕ) (hc : Reads c) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => direction (pos (d x) (c x)) (pos (d x) (a x)) =
      -direction (pos (d x) (a x)) (pos (d x) (b x))) := by
  have axis {f g k : α → ℕ} (hf : Reads f) (hg : Reads g) (hk : Reads k) :=
    ((Checks.lt hf hg).and (Checks.lt hk hg)).or
      (((Checks.lt hg hf).and (Checks.lt hg hk)).or ((Checks.eq hf hg).and (Checks.eq hk hg)))
  simp only [direction, Prod.mk.injEq, Prod.neg_mk, sign_iff]
  simpa [pos] using (axis hc.snd.fst.fst ha.snd.fst.fst hb.snd.fst.fst).and
    (axis hc.snd.fst.snd ha.snd.fst.snd hb.snd.fst.snd)

private theorem testMoves {L : α → List Entry} (d : α → ℕ)
    (hl : Reads L) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => Moves (d x) (L x) (a x) (b x)) := by
  have hx := Checks.eq ha.snd.fst.fst hb.snd.fst.fst
  have hy := Checks.eq ha.snd.fst.snd hb.snd.fst.snd
  have same : Checks (fun x => pos (d x) (a x) = pos (d x) (b x)) := by
    simpa [pos] using hx.and hy
  have line : Checks (fun x => (pos (d x) (a x)).1 = (pos (d x) (b x)).1 ∨
      (pos (d x) (a x)).2 = (pos (d x) (b x)).2) := by
    simpa [pos] using hx.or hy
  unfold Moves
  apply Checks.and (same.imp (Checks.eq ha.fst hb.fst))
  apply Checks.imp (Checks.eq (Readable.add ha.fst (Reads.const 1)) hb.fst)
  apply Checks.and line
  apply Checks.all hl
  have C := (Reads.self (α := α × Entry)).snd
  apply Checks.and ((testBetween (fun t => d t.1) ha.lift hb.lift C).imp
    (Checks.lt C.fst ha.fst.lift))
  exact (Checks.eq (Readable.add C.fst (Reads.const 1)) ha.fst.lift).imp
    (testReverse (fun t => d t.1) C ha.lift hb.lift).not

end

private theorem testCheck : Checks (fun x : HiroimonoInstance × Certificate =>
    Check x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let D := HiroimonoInstance × Certificate
  have h := Reads.self (α := D)
  have a := (Reads.self (α := D × Entry)).snd
  have rows := h.snd.snd.snd
  unfold Check
  apply Checks.and (Checks.lengthEq h.fst h.snd.fst)
  apply Checks.and
  · apply Checks.any rows
    exact Checks.eq (Readable.add a.fst (Reads.const 1)) h.snd.fst.lift
  apply Checks.all rows
  apply Checks.and
  · apply Checks.or (Checks.eq a.fst (Reads.const 0))
    apply Checks.any rows.lift
    exact Checks.eq (Readable.add Reads.self.snd.fst (Reads.const 1)) a.fst.lift
  apply Checks.and
  · apply Checks.any h.fst.lift
    exact testMatches h.snd.snd.fst.lift.lift a.lift Reads.self.snd
  · apply Checks.all rows.lift
    exact testMoves (fun t => t.1.1.2.2.1) rows.lift.lift a.lift Reads.self.snd

/-! ### Soundness -/

private theorem checkSound {i : HiroimonoInstance} {n d : ℕ} {L : List Entry}
    (h : Check i n d L) : WellFormed i ∧ HiroimonoFeasible i := by
  obtain ⟨hlen, ⟨last, hl, hend⟩, hall⟩ := h
  have cover (j : Fin n) : ∃ a ∈ L, a.1 = j.val := by
    have hj : j.val ≤ last.1 := by omega
    generalize j.val = m at hj ⊢
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨last, hl, rfl⟩
    | of_succ k _ ih =>
      obtain ⟨a, ha, hka⟩ := ih
      rcases (hall a ha).1 with hzero | ⟨c, hc, hca⟩
      · omega
      · exact ⟨c, hc, by omega⟩
  choose e he ht using cover
  let order := List.ofFn (fun j => pos d (e j))
  have hlen' : order.length = n := List.length_ofFn
  have hm (j k : Fin n) : Moves d L (e j) (e k) := (hall _ (he j)).2.2 _ (he k)
  have nd : order.Nodup := by
    apply List.nodup_ofFn.mpr
    intro j k hjk
    exact Fin.ext ((ht j).symm.trans (((hm j k).1 hjk).trans (ht k)))
  have sub : order ⊆ stones i := by
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨p, hp, hmatch⟩ := (hall _ (he j)).2.1
    refine List.mem_map.mpr ⟨p, hp, ?_⟩
    unfold Matches at hmatch
    simp only [GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt, pos,
      Prod.mk.injEq]
    omega
  have perm : order.Perm (stones i) :=
    (List.subperm_of_subset nd sub).perm_of_length_le (by simpa [stones, hlen'] using hlen.le)
  refine ⟨⟨fun hi => by simp [hi] at hlen; omega, perm.nodup_iff.mp nd⟩, order, perm, ?_⟩
  intro k hk
  let u : Fin n := ⟨k, by omega⟩
  let v : Fin n := ⟨k + 1, by omega⟩
  obtain ⟨line, rest⟩ := (hm u v).2 (by rw [ht, ht])
  have hu : order[k] = pos d (e u) := List.getElem_ofFn _
  have hv : order[k + 1] = pos d (e v) := List.getElem_ofFn _
  rw [hu, hv]
  refine ⟨line, ?_, ?_⟩
  · intro z hz hbet
    have hz' := perm.mem_iff.mpr hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz'
    rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hj), nd.idxOf_getElem j hj]
    let w : Fin n := ⟨j, by omega⟩
    have hw : order[j] = pos d (e w) := List.getElem_ofFn _
    rw [hw] at hbet
    have hlt := (rest _ (he w)).1 hbet
    rw [ht, ht] at hlt
    exact hlt
  · intro hk0
    let w : Fin n := ⟨k - 1, by omega⟩
    have hw : order[k - 1] = pos d (e w) := List.getElem_ofFn _
    rw [hw]
    exact (rest _ (he w)).2 (by rw [ht, ht]; exact Nat.sub_add_cancel hk0)

/-! ### Constructing a short certificate -/

-- Even a noncanonical natural payload uses at most one implicit top bit.
private theorem coordBound {x : List Bool} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    {p : PointCode} (hp : p ∈ i) :
    p.1.1 < 2 ^ (x.length + 1) ∧ p.1.2 < 2 ^ (x.length + 1) ∧
    p.2.1 < 2 ^ (x.length + 1) ∧ p.2.2 < 2 ^ (x.length + 1) := by
  let width (q : PointCode) := max (max q.1.1.size q.1.2.size) (max q.2.1.size q.2.2.size)
  have hsum := sum_le_of_decode (fun q => width q - 1) (fun s q hq => by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := q
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hq
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts ha
    obtain ⟨w, z, rfl, hw, hz⟩ := decoded_pair_parts hb
    have bound {y : List Bool} {r : ℕ} (hy : bitDecode y = some r) : r.size ≤ y.length + 1 := by
      rw [← Option.some.inj hy, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le y
    have := bound hu
    have := bound hv
    have := bound hw
    have := bound hz
    simp only [width, List.length_append, length_delimit]
    omega) hx
  have h : width p - 1 ≤ x.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => width q - 1) hp)).trans hsum
  simpa only [width, Nat.sub_le_iff_le_add, max_le_iff, Nat.size_le, and_assoc] using h

private def pickup (d k : ℕ) (p : PointCode) : Entry :=
  (k, (p.1.1 + d - p.1.2, p.2.1 + d - p.2.2), (p.1.1 + d, p.2.1 + d))

private theorem pickupLength {x : List Bool} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    {p : PointCode} (hp : p ∈ i) (k : ℕ) (hk : k < i.length) :
    (bitEncode (pickup (2 ^ (x.length + 1)) k p)).length ≤ 11 * (x.length + 2) + 5 := by
  have hi := decoded_list_length_le hx
  have hs := size_le_self k
  obtain ⟨hx₁, _, hy₁, _⟩ := coordBound hx hp
  let d := 2 ^ (x.length + 1)
  have bound {r : ℕ} (hr : r < d) (s : ℕ) : (r + d - s).size ≤ x.length + 2 := by
    rw [Nat.size_le, pow_succ]
    unfold d at *
    omega
  have h₁ := bound hx₁ p.1.2
  have h₂ := bound hy₁ p.2.2
  have h₃ := bound hx₁ 0
  have h₄ := bound hy₁ 0
  simp only [Nat.sub_zero] at h₃ h₄
  change (bitEncode (pickup d k p)).length ≤ _
  simp only [pickup, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem checkComplete {x : List Bool} {i : HiroimonoInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : HiroimonoFeasible i) :
    ∃ t : Certificate, (bitEncode t).length ≤ 64 * (x.length + 1) ^ 2 ∧
      Check i t.1 t.2.1 t.2.2 := by
  obtain ⟨order, perm, legal⟩ := hf
  have hlen : order.length = i.length := by simpa [stones] using perm.length_eq
  have nd := perm.nodup_iff.mpr hw.2
  have hn : 0 < order.length := hlen.symm ▸ List.length_pos_of_ne_nil hw.1
  have repr (j : Fin order.length) : ∃ p ∈ i, GeometricTravelingSalesman.point p = order[j.val] :=
    List.mem_map.mp (perm.mem_iff.mp (List.getElem_mem j.isLt))
  choose p hp hpt using repr
  let d := 2 ^ (x.length + 1)
  let e (j : Fin order.length) := pickup d j.val (p j)
  let L := List.ofFn e
  have mem (j : Fin order.length) : e j ∈ L := List.mem_ofFn.mpr ⟨j, rfl⟩
  have time (j : Fin order.length) : (e j).1 = j.val := rfl
  have matchP (j : Fin order.length) : Matches d (e j) (p j) := by
    obtain ⟨-, h₁, -, h₂⟩ := coordBound hx (hp j)
    exact ⟨rfl, Nat.sub_add_cancel (h₁.le.trans (Nat.le_add_left _ _)),
      rfl, Nat.sub_add_cancel (h₂.le.trans (Nat.le_add_left _ _))⟩
  have position (j : Fin order.length) : pos d (e j) = order[j.val] := by
    rw [← hpt]
    have h := matchP j
    unfold Matches at h
    simp only [GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt, pos,
      Prod.mk.injEq]
    omega
  refine ⟨(order.length, d, L), ?_, hlen.symm, ?_, ?_⟩
  · have hL := length_bitEncode_list_le (l := L) (m := 11 * (x.length + 2) + 5)
      (fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact pickupLength hx (hp j) j.val (by rw [← hlen]; exact j.isLt))
    have hn' : order.length ≤ x.length := hlen.le.trans (decoded_list_length_le hx)
    have hs := size_le_self order.length
    have hlenL : L.length = order.length := List.length_ofFn
    rw [hlenL] at hL
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, d, Nat.size_pow]
    nlinarith [Nat.mul_le_mul_right (2 * (11 * (x.length + 2) + 5) + 1) hn']
  · exact ⟨_, mem ⟨order.length - 1, by omega⟩, Nat.sub_add_cancel hn⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨?_, ⟨_, hp j, matchP j⟩, ?_⟩
    · by_cases hj : j.val = 0
      · exact .inl hj
      · exact .inr ⟨_, mem ⟨j.val - 1, by omega⟩, Nat.sub_add_cancel (by omega : 1 ≤ j.val)⟩
    intro b hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    simp only [Moves, time, position]
    refine ⟨fun heq => congrArg Fin.val (nd.get_inj_iff.mp heq), fun hjk => ?_⟩
    have hstep := legal j.val (by omega)
    simp only [hjk] at hstep
    refine ⟨hstep.1, ?_⟩
    intro c hc
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
    rw [time, position]
    refine ⟨fun hbet => ?_, fun hr => ?_⟩
    · have hr := List.getElem_mem (l := order) r.isLt
      have ht := hstep.2.1 _ (perm.mem_iff.mp hr) hbet
      rw [List.mem_take_iff_idxOf_lt hr, nd.idxOf_getElem] at ht
      exact ht
    · have ht := hstep.2.2 (by omega)
      simpa only [show j.val - 1 = r.val by omega] using ht

/-- **HIROIMONO (Goishi Hiroi) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hiroimono_mem_NP :
    hiroimonoDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hpoint := polyDecodable_prod hpair hpair
  have hi : PolyDecodable HiroimonoInstance := polyDecodable_list hpoint
  have entries := polyDecodable_list (polyDecodable_prod hn hpoint)
  have hc : PolyDecodable Certificate := polyDecodable_prod hn (polyDecodable_prod hn entries)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ HiroimonoFeasible i)
    (check := fun i t => Check i t.1 t.2.1 t.2.2) hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) testCheck (fun _ _ h => checkSound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := HiroimonoInstance) x <;> simp [hiroimonoDec, hx]
  · obtain ⟨t, ht, h⟩ := checkComplete hx hg.1 hg.2
    exact ⟨t, h, by simpa using ht⟩

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
