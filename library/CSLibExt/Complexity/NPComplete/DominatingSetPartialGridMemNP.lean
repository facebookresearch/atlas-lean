/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Sparse certificates for dominating sets on partial grids

The vertex count is binary. Only endpoints need coordinates; every other vertex can be
placed separately and must belong to the dominating set. So the certificate lists the
*complement* of the set. Numbered rows witness lower bounds on the number of distinct
omissions and on the number of distinct edges, without iterating over the vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-! ### Checking bounded formulas on decoded data -/

private abbrev Word := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Raw payloads need not be canonical. A projection only has to preserve decoding.
private def Reads (f : A → B) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ {x a}, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ t : Word → Bool, IsPolyTime t ∧ ∀ {x a}, bitDecode x = some a → (t x = true ↔ P a)

private theorem Reads.self : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun h => (decode_pair_fields (e h)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun h => (decode_pair_fields (e h)).2⟩

private theorem Reads.zero : Reads (fun _ : A => (0 : ℕ)) :=
  ⟨_, polyConst [], fun _ => rfl⟩

-- Evaluate the successor directly on normalized bits. The scan state says whether the
-- initial run of low one bits has ended.
private def nextBits := scan (fun done b : Bool => (done || !b, [if done then b else !b]))
  (fun done => if done then [] else [true])

private theorem nextBits_positive (p : PosNum) :
    nextBits false (encodePosNum p) = encodePosNum p.succ := by
  have passthrough (bs : Word) : nextBits true bs = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (b :: ·) ih
  induction p with
  | one => rfl
  | bit0 p => exact congrArg (true :: ·) (passthrough (encodePosNum p))
  | bit1 p ih => exact congrArg (false :: ·) ih

private theorem Reads.next {f : A → ℕ} (h : Reads f) : Reads (fun a => f a + 1) := by
  obtain ⟨g, hg, e⟩ := h
  have ht : IsPolyTime (nextBits false) := polyScan _ _ _
  refine ⟨_, (hg.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp ht,
    fun {x a} hx => ?_⟩
  have hv : decodeNat (g x) = f a := Option.some.inj (e hx)
  have hs : nextBits false (encodeNat (f a)) = encodeNat (f a + 1) := by
    unfold encodeNat
    rw [Nat.cast_add_one, Num.add_one]
    cases (f a : Num) with
    | zero => rfl
    | pos p => exact nextBits_positive p
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hv, hs]
  exact bitDecode_bitEncode _

private theorem Tests.cmp {f g : A → ℕ} (hf : Reads f) (hg : Reads g)
    (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hR : ∀ {u v : Word → Word}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => decide (R (decodeNat (u s)) (decodeNat (v s)))) :
    Tests (fun a => R (f a) (g a)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, hR hu hv, fun {x a} hx => ?_⟩
  rw [decide_eq_true_iff, Option.some.inj (eu hx), Option.some.inj (ev hx)]

private theorem Tests.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := cmp hf hg Eq polyNatEq

private theorem Tests.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := cmp hf hg (· < ·) polyNatLt

private theorem Tests.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, fun {x a} hx => ?_⟩
  rw [frameCountEq_decode (eu hx), decide_eq_true_iff, Option.some.inj (ev hx)]

private theorem Tests.neg {P : A → Prop} (h : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, polyNotB ht, fun hx => by simp [← e hx]⟩

private theorem Tests.both {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨t, ht, et⟩ := hp
  obtain ⟨u, hu, eu⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and ht hu, fun hx => by rw [Bool.and_eq_true, et hx, eu hx]⟩

private theorem Tests.either {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∨ Q a) := by
  obtain ⟨t, ht, et⟩ := hp
  obtain ⟨u, hu, eu⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or ht hu, fun hx => by rw [Bool.or_eq_true, et hx, eu hx]⟩

private theorem decodePack {x y : Word} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := A) p, bitDecode (α := B) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [hx, hy]

private theorem Tests.someRow {f : A → List B} {P : A → B → Prop} (hf : Reads f)
    (hp : Tests (fun z : A × B => P z.1 z.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨t, ht, et⟩ := hp
  have hi : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := fun x y => t (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) hi hu, fun {x a} hx => ?_⟩
  rw [anyF_decode (Q := fun b => decide (P a b)) (eu hx) (fun y b hy => ?_)]
  · simp
  · exact Bool.eq_iff_iff.mpr ((et (decodePack hx hy)).trans decide_eq_true_iff.symm)

private theorem Tests.each {f : A → List B} {P : A → B → Prop} (hf : Reads f)
    (hp : Tests (fun z : A × B => P z.1 z.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  simpa only [not_exists, not_and, not_not] using
    (Tests.someRow (P := fun a b => ¬ P a b) hf hp.neg).neg

private theorem Tests.imp {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem Tests.pairEq {f g : A → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  simpa only [Prod.ext_iff] using (Tests.eq hf.left hg.left).both (Tests.eq hf.right hg.right)

/-! ### The certificate -/

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Table := List Row
private abbrev Edges := List (ℕ × ℕ)

-- ((edge count m, proposed size a), numbered edges, numbered omissions, drawing).
-- Number edges from 0 to m-1, omissions from a to n-1. The latter certify at least
-- n-a distinct omitted vertices even if the verifier sees repeated rows. Use (v,0)
-- for an omission so that the same counting argument works for both tables.
private abbrev Cert := (ℕ × ℕ) × Table × Table × Table

-- Each number in [a,b) occurs, and the same item cannot stand for two numbers.
private def Numbers (a b : ℕ) (l : Table) : Prop :=
  (a = b ∨ ∃ r ∈ l, r.1 = a) ∧
  (∀ r ∈ l, r.1 + 1 = b ∨ ∃ s ∈ l, s.1 = r.1 + 1) ∧
  ∀ r ∈ l, ∀ s ∈ l, r.2 = s.2 → r.1 = s.1

private def EdgesOK (n m : ℕ) (E : Edges) (l : Table) : Prop :=
  E.length = m ∧ Numbers 0 m l ∧ (∀ r ∈ l, ∃ e ∈ E, e = r.2) ∧
  ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ ¬ e.1 = e.2 ∧ ¬ ∃ f ∈ E, f.1 = e.2 ∧ f.2 = e.1

private def Omitted (a n : ℕ) (E : Edges) (d : Table) : Prop :=
  Numbers a n d ∧ ∀ r ∈ d, r.2.2 = 0 ∧ ∃ e ∈ E,
    (e.1 = r.2.1 ∧ ¬ ∃ s ∈ d, s.2.1 = e.2) ∨ (e.2 = r.2.1 ∧ ¬ ∃ s ∈ d, s.2.1 = e.1)

private def UnitStep (p q : ℕ × ℕ) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

private def Drawing (E : Edges) (g : Table) : Prop :=
  (∀ r ∈ g, ∀ s ∈ g, (r.1 = s.1 → r.2 = s.2) ∧ (r.2 = s.2 → r.1 = s.1)) ∧
  ∀ e ∈ E, ∃ r ∈ g, ∃ s ∈ g, r.1 = e.1 ∧ s.1 = e.2 ∧ UnitStep r.2 s.2

private def Accept (z : DominatingSetInstance × Cert) : Prop :=
  0 < z.1.2.2 ∧ ¬ z.1.1 < z.1.2.2 ∧ ¬ z.1.2.2 < z.2.1.2 ∧
  EdgesOK z.1.1 z.2.1.1 z.1.2.1 z.2.2.1 ∧ Omitted z.2.1.2 z.1.1 z.1.2.1 z.2.2.2.1 ∧
  Drawing z.1.2.1 z.2.2.2.2

-- Apply the closure lemmas following the logical structure, down to field projections.
private theorem tests_accept : Tests Accept := by
  unfold Accept EdgesOK Omitted Drawing Numbers UnitStep
  repeat' first
    | apply Tests.both
    | apply Tests.either
    | apply Tests.neg
    | apply Tests.each
    | apply Tests.someRow
    | apply Tests.imp
    | apply Tests.count
    | apply Tests.eq
    | apply Tests.pairEq
    | apply Tests.lt
    | apply Reads.self
    | apply Reads.zero
    | apply Reads.next
    | apply Reads.left
    | apply Reads.right

/-! ### Counting the distinct entries -/

private theorem Numbers.bound {a b : ℕ} {l : Table} (h : Numbers a b l)
    {S : Finset (ℕ × ℕ)} (hs : ∀ r ∈ l, r.2 ∈ S) : b - a ≤ S.card := by
  have all (j : ℕ) (hj : a ≤ j) (hj' : j < b) : ∃ r ∈ l, r.1 = j := by
    induction j, hj using Nat.le_induction with
    | base => exact h.1.resolve_left (by omega)
    | succ j _ ih =>
      obtain ⟨r, hr, er⟩ := ih (by omega)
      rw [← er]
      exact (h.2.1 r hr).resolve_left (by omega)
  have hit (j : Fin (b - a)) : ∃ r ∈ l, r.1 = a + j.val := all _ (by omega) (by omega)
  choose row mem tag using hit
  let f : Fin (b - a) → S := fun j => ⟨(row j).2, hs _ (mem j)⟩
  have hinj : Function.Injective f := by
    intro j k e
    have ht := h.2.2 _ (mem j) _ (mem k) (congrArg Subtype.val e)
    rw [tag, tag] at ht
    exact Fin.ext (Nat.add_left_cancel ht)
  simpa using Fintype.card_le_of_injective f hinj

private theorem number (S : Finset (ℕ × ℕ)) (a b : ℕ) (hab : a + S.card = b) :
    ∃ l : Table, Numbers a b l ∧ l.length = S.card ∧ ∀ r ∈ l, r.1 < b ∧ r.2 ∈ S := by
  let row : S → Row := fun v => (a + (S.equivFin v).val, v.val)
  let l := S.attach.toList.map row
  have hit (j : ℕ) (hj : a ≤ j) (hj' : j < b) : ∃ r ∈ l, r.1 = j := by
    let k : Fin S.card := ⟨j - a, by omega⟩
    refine ⟨row (S.equivFin.symm k), List.mem_map_of_mem (by simp), ?_⟩
    simp [row, k, Nat.add_sub_of_le hj]
  have info : ∀ r ∈ l, r.1 < b ∧ r.2 ∈ S := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.add_lt_add_left (S.equivFin v).isLt a |>.trans_eq hab, v.property⟩
  refine ⟨l, ⟨?_, ?_, ?_⟩, by simp [l], info⟩
  · exact or_iff_not_imp_left.mpr fun h => hit a le_rfl (by omega)
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    have h := (info _ hr).1
    exact or_iff_not_imp_left.mpr fun he => hit _ (by dsimp [row]; omega) (by omega)
  · intro r hr s hs he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
    exact congrArg (fun u => (row u).1) (Subtype.ext he : v = w)

private theorem EdgesOK.sound {i : DominatingSetInstance} {m : ℕ} {l : Table}
    (h : EdgesOK i.1 m i.2.1 l) : DominatingSet.WellFormed i := by
  obtain ⟨rfl, hnum, hmem, he⟩ := h
  have hb := hnum.bound (S := i.2.1.toFinset) fun r hr => by
    obtain ⟨e, he', h'⟩ := hmem r hr
    exact List.mem_toFinset.mpr (h' ▸ he')
  have hn : i.2.1.toFinset.card = i.2.1.length :=
    le_antisymm (List.toFinset_card_le _) (by simpa using hb)
  refine ⟨(Multiset.toFinset_card_eq_card_iff_nodup
    (m := (i.2.1 : Multiset (ℕ × ℕ)))).mp hn, fun e hm => ?_⟩
  obtain ⟨hu, hv, hne, hnrev⟩ := he e hm
  exact ⟨hu, hv, hne, fun hr => hnrev ⟨_, hr, rfl, rfl⟩⟩

/-! ### Omissions are all incident with edges -/

private def active (i : DominatingSetInstance) : Finset (Fin i.1) :=
  Finset.univ.filter fun v => v.val ∈ i.2.1.toFinset.image Prod.fst ∪ i.2.1.toFinset.image Prod.snd

private theorem active_card (i : DominatingSetInstance) : (active i).card ≤ 2 * i.2.1.length := by
  have h := Finset.card_le_card_of_injOn (s := active i)
    (t := i.2.1.toFinset.image Prod.fst ∪ i.2.1.toFinset.image Prod.snd) Fin.val
    (fun _ hm => (Finset.mem_filter.mp hm).2) Fin.val_injective.injOn
  rw [two_mul]
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (List.toFinset_card_le _))
    (Finset.card_image_le.trans (List.toFinset_card_le _))))

private theorem ends {i : DominatingSetInstance} {u v : Fin i.1}
    (he : (u.val, v.val) ∈ i.2.1) : u ∈ active i ∧ v ∈ active i := by
  have hm := List.mem_toFinset.mpr he
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩⟩

private def mark {n : ℕ} (v : Fin n) : ℕ × ℕ := (v.val, 0)

private theorem Omitted.sound {i : DominatingSetInstance} {a : ℕ} {d : Table}
    (hw : DominatingSet.WellFormed i) (ha : a ≤ i.2.2) (h : Omitted a i.1 i.2.1 d) :
    DominatingSetFeasible i := by
  classical
  let T : Finset (Fin i.1) := Finset.univ.filter fun v => ∃ r ∈ d, r.2.1 = v.val
  have mem (v : Fin i.1) : v ∈ T ↔ ∃ r ∈ d, r.2.1 = v.val := by simp [T]
  have covered (r : Row) (hr : r ∈ d) : ∃ v : Fin i.1, mark v = r.2 ∧
      ∃ u ∈ Tᶜ, (Graph i).Adj u v := by
    obtain ⟨hz, e, he, he'⟩ := h.2 r hr
    obtain ⟨hx, hy, hne, -⟩ := hw.2 e he
    let x : Fin i.1 := ⟨e.1, hx⟩
    let y : Fin i.1 := ⟨e.2, hy⟩
    have hxy : (Graph i).Adj x y := (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases he' with ⟨ex, hn⟩ | ⟨ey, hn⟩
    · exact ⟨x, Prod.ext ex hz.symm, y, Finset.mem_compl.mpr (mt (mem y).mp hn), hxy.symm⟩
    · exact ⟨y, Prod.ext ey hz.symm, x, Finset.mem_compl.mpr (mt (mem x).mp hn), hxy⟩
  refine ⟨Tᶜ, ?_, fun v => ?_⟩
  · have hb := h.1.bound (S := T.image mark) fun r hr => by
      obtain ⟨v, ev, -⟩ := covered r hr
      exact Finset.mem_image.mpr ⟨v, (mem v).mpr ⟨r, hr, (congrArg Prod.fst ev).symm⟩, ev⟩
    have := hb.trans Finset.card_image_le
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · by_cases hv : v ∈ T
    · obtain ⟨r, hr, er⟩ := (mem v).mp hv
      obtain ⟨w, ew, hu⟩ := covered r hr
      have : w = v := Fin.ext ((congrArg Prod.fst ew).trans er)
      exact Or.inr (this ▸ hu)
    · exact Or.inl (Finset.mem_compl.mpr hv)

private def Small (n m : ℕ) (l : Table) : Prop :=
  l.length ≤ 2 * m ∧ ∀ r ∈ l, r.1 ≤ max n m ∧ r.2.1 ≤ n ∧ r.2.2 ≤ n

private theorem omissions {i : DominatingSetInstance} (hf : DominatingSetFeasible i) :
    ∃ a d, a ≤ i.2.2 ∧ a ≤ i.1 ∧ Omitted a i.1 i.2.1 d ∧ Small i.1 i.2.1.length d := by
  obtain ⟨S, hs, hdom⟩ := hf
  have hsub : Sᶜ ⊆ active i := by
    intro v hv
    obtain ⟨u, -, he⟩ := (hdom v).resolve_left (Finset.mem_compl.mp hv)
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp he).2 with h | h
    · exact (ends (i := i) (u := u) (v := v) h).2
    · exact (ends (i := i) (u := v) (v := u) h).1
  have hc : S.card + (Sᶜ.image mark).card = i.1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (congrArg Prod.fst h)),
      Nat.add_comm, Finset.card_compl_add_card, Fintype.card_fin]
  obtain ⟨d, hd, hl, hm⟩ := number _ _ _ hc
  have get (r : Row) (hr : r ∈ d) : ∃ v ∈ Sᶜ, mark v = r.2 := Finset.mem_image.mp (hm r hr).2
  have out (u : Fin i.1) (hu : u ∈ S) : ¬ ∃ s ∈ d, s.2.1 = u.val := by
    rintro ⟨s, hs', he⟩
    obtain ⟨v, hv, ev⟩ := get s hs'
    have : v = u := Fin.ext ((congrArg Prod.fst ev).trans he)
    exact Finset.mem_compl.mp hv (this.symm ▸ hu)
  refine ⟨S.card, d, hs, by omega, ⟨hd, fun r hr => ?_⟩, ?_, fun r hr => ?_⟩
  · obtain ⟨v, hv, ev⟩ := get r hr
    obtain ⟨u, hu, he⟩ := (hdom v).resolve_left (Finset.mem_compl.mp hv)
    refine ⟨(congrArg Prod.snd ev).symm, ?_⟩
    have hv' : v.val = r.2.1 := congrArg Prod.fst ev
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp he).2 with h | h
    · exact ⟨_, h, Or.inr ⟨hv', out u hu⟩⟩
    · exact ⟨_, h, Or.inl ⟨hv', out u hu⟩⟩
  · rw [hl]
    exact Finset.card_image_le.trans ((Finset.card_le_card hsub).trans (active_card i))
  · obtain ⟨v, -, ev⟩ := get r hr
    rw [← ev]
    exact ⟨(hm r hr).1.le.trans (le_max_left _ _), v.isLt.le, Nat.zero_le _⟩

/-! ### Compressing a grid drawing -/

-- Gaps in the list of occupied coordinates can be discarded independently on each axis.
private def rankOn (s : Finset ℤ) (a : ℤ) := (s.filter (· < a)).card

private theorem rank_strict (s : Finset ℤ) : StrictMonoOn (rankOn s) s := by
  intro a ha b _ hab
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩
  intro x hx
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hmem, hlt.trans hab⟩

private theorem rank_step {s : Finset ℤ} {a b : ℤ} (ha : a ∈ s) (hab : a ⋖ b) :
    rankOn s a + 1 = rankOn s b := by
  have h : s.filter (· < b) = insert a (s.filter (· < a)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxb⟩
      rcases lt_trichotomy x a with h | h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl h
      · exact (hab.2 h hxb).elim
    · rintro (rfl | ⟨hx, hxa⟩)
      · exact ⟨ha, hab.lt⟩
      · exact ⟨hx, hxa.trans hab.lt⟩
  unfold rankOn
  rw [h, Finset.card_insert_of_notMem (by simp)]

private abbrev grid := SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ

private theorem compress {i : DominatingSetInstance} (f : (Graph i).Copy grid) :
    ∃ p : Fin i.1 → ℕ × ℕ, Function.Injective p ∧
      (∀ v, (p v).1 ≤ i.1 ∧ (p v).2 ≤ i.1) ∧
      ∀ u v, (Graph i).Adj u v → UnitStep (p u) (p v) := by
  let X := Finset.univ.image fun v => (f v).1
  let Y := Finset.univ.image fun v => (f v).2
  have hx (v) : (f v).1 ∈ X := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hy (v) : (f v).2 ∈ Y := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  refine ⟨fun v => (rankOn X (f v).1, rankOn Y (f v).2), ?_, ?_, ?_⟩
  · intro u v huv
    exact f.injective (Prod.ext ((rank_strict X).injOn (hx u) (hx v) (congrArg Prod.fst huv))
      ((rank_strict Y).injOn (hy u) (hy v) (congrArg Prod.snd huv)))
  · intro v
    have h : (Finset.univ : Finset (Fin i.1)).card = i.1 := by simp
    exact ⟨(Finset.card_filter_le X _).trans (Finset.card_image_le.trans_eq h),
      (Finset.card_filter_le Y _).trans (Finset.card_image_le.trans_eq h)⟩
  · intro u v huv
    have hadj : grid.Adj (f u) (f v) := f.toHom.map_rel huv
    rw [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, SimpleGraph.hasse_adj] at hadj
    rcases hadj with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨h.imp (rank_step (hx u)) (rank_step (hx v)), congrArg (rankOn Y) e⟩
    · exact Or.inr ⟨h.imp (rank_step (hy u)) (rank_step (hy v)), congrArg (rankOn X) e⟩

private theorem drawing {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (hc : (Graph i).IsContained grid) : ∃ g, Drawing i.2.1 g ∧ Small i.1 i.2.1.length g := by
  obtain ⟨f⟩ := hc
  obtain ⟨p, hi, hp, he⟩ := compress f
  let row := fun v : Fin i.1 => (v.val, p v)
  let g := (active i).toList.map row
  have mem (v : Fin i.1) (h : v ∈ active i) : row v ∈ g :=
    List.mem_map_of_mem (Finset.mem_toList.mpr h)
  refine ⟨g, ⟨?_, ?_⟩, by simpa [g] using active_card i, ?_⟩
  · intro r hr s hs
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨fun h => congrArg p (Fin.ext h), fun h => congrArg Fin.val (hi h)⟩
  · intro e h
    obtain ⟨h₁, h₂, hn, -⟩ := hw.2 e h
    let u : Fin i.1 := ⟨e.1, h₁⟩
    let v : Fin i.1 := ⟨e.2, h₂⟩
    obtain ⟨hu, hv⟩ := ends (i := i) (u := u) (v := v) h
    exact ⟨_, mem u hu, _, mem v hv, rfl, rfl, he u v ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun heq => hn (congrArg Fin.val heq), Or.inl h⟩)⟩
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨v.isLt.le.trans (le_max_left _ _), hp v⟩

private def point (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)

private theorem UnitStep.adj {p q : ℕ × ℕ} (h : UnitStep p q) : grid.Adj (point p) (point q) := by
  have step {x y : ℕ} (h : x + 1 = y) : (x : ℤ) ⋖ (y : ℤ) :=
    ⟨by omega, fun _ _ _ => by omega⟩
  rw [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, SimpleGraph.hasse_adj]
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact Or.inl ⟨h.imp step step, congrArg Nat.cast e⟩
  · exact Or.inr ⟨h.imp step step, congrArg Nat.cast e⟩

-- Vertices missing from the table get fresh positions on a negative column.
private theorem Drawing.sound {i : DominatingSetInstance} {g : Table} (hg : Drawing i.2.1 g) :
    (Graph i).IsContained grid := by
  classical
  have place (v : Fin i.1) : ∃ p : ℤ × ℤ,
      (∃ r ∈ g, r.1 = v.val ∧ p = point r.2) ∨
      ((¬ ∃ r ∈ g, r.1 = v.val) ∧ p = (-1, (v.val : ℤ))) := by
    by_cases h : ∃ r ∈ g, r.1 = v.val
    · obtain ⟨r, hr, e⟩ := h
      exact ⟨_, Or.inl ⟨_, hr, e, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  choose p hp using place
  have located {v : Fin i.1} {r : Row} (hr : r ∈ g) (e : r.1 = v.val) : p v = point r.2 := by
    rcases hp v with ⟨s, hs, e', h⟩ | ⟨h, -⟩
    · exact h.trans (congrArg point ((hg.1 s hs r hr).1 (e'.trans e.symm)))
    · exact (h ⟨r, hr, e⟩).elim
  have edge (u v : Fin i.1) (he : (u.val, v.val) ∈ i.2.1) : grid.Adj (p u) (p v) := by
    obtain ⟨r, hr, s, hs, er, es, h⟩ := hg.2 _ he
    rw [located hr er, located hs es]
    exact h.adj
  refine ⟨⟨⟨p, ?_⟩, ?_⟩⟩
  · intro u v h
    exact ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim (edge u v) fun e => (edge v u e).symm
  · intro u v h
    change p u = p v at h
    rcases hp u with ⟨r, hr, er, eu⟩ | ⟨-, eu⟩ <;>
      rcases hp v with ⟨s, hs, es, ev⟩ | ⟨-, ev⟩ <;> rw [eu, ev] at h
    · have he : r.2 = s.2 := by simpa [point, Prod.ext_iff] using h
      exact Fin.ext (er.symm.trans (((hg.1 r hr s hs).2 he).trans es))
    · have := congrArg Prod.fst h
      dsimp [point] at this
      omega
    · have := congrArg Prod.fst h
      dsimp [point] at this
      omega
    · exact Fin.ext (Int.natCast_inj.mp (congrArg Prod.snd h))

/-! ### Certificate length on the actual encoding -/

private theorem Small.bits {n m N : ℕ} {l : Table} (h : Small n m l) (hn : n.size ≤ N)
    (hm : m ≤ N) : (bitEncode l).length ≤ 2 * N * (10 * N + 5) := by
  have hmax : (max n m).size ≤ N := by
    rcases le_total n m with h | h
    · rw [max_eq_right h]
      exact Nat.size_le.mpr (lt_of_le_of_lt hm Nat.lt_two_pow_self)
    · rwa [max_eq_left h]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (10 * N + 5) ?_).trans ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hr₁, hr₂, hr₃⟩ := h.2 r hr
    have h₁ := (Nat.size_le_size hr₁).trans hmax
    have h₂ := (Nat.size_le_size hr₂).trans hn
    have h₃ := (Nat.size_le_size hr₃).trans hn
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2)).length ≤ _
    rw [length_delimit, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.1.trans (Nat.mul_le_mul_left _ hm))

private theorem complete {x : Word} {i : DominatingSetInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DominatingSetFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 ∧ Accept (i, c) := by
  obtain ⟨he, hk, hkn, hc⟩ := hw
  obtain ⟨a, d, hak, han, hd, sd⟩ := omissions hf
  obtain ⟨g, hg, sg⟩ := drawing he hc
  obtain ⟨l, hl, hlen, hrow⟩ := number i.2.1.toFinset 0 i.2.1.length
    (by rw [Nat.zero_add, List.toFinset_card_of_nodup he.1])
  have sl : Small i.1 i.2.1.length l := by
    refine ⟨by rw [hlen, List.toFinset_card_of_nodup he.1]; omega, fun r hr => ?_⟩
    obtain ⟨ht, hm⟩ := hrow r hr
    obtain ⟨hu, hv, -⟩ := he.2 _ (List.mem_toFinset.mp hm)
    exact ⟨ht.le.trans (le_max_right _ _), hu.le, hv.le⟩
  refine ⟨((i.2.1.length, a), l, d, g), ?_, hk, not_lt.mpr hkn, not_lt.mpr hak,
    ⟨rfl, hl, fun r hr => ⟨_, List.mem_toFinset.mp (hrow r hr).2, rfl⟩, ?_⟩, hd, hg⟩
  · have hm := decoded_middle_list_length_le (bs := i.2.1) hx
    have hn : i.1.size ≤ x.length := by
      obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts (a := i.1) hx
      have ht := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at ht
      rw [List.length_append, length_delimit]
      omega
    have ha := (Nat.size_le_size han).trans hn
    have hms : i.2.1.length.size ≤ x.length :=
      Nat.size_le.mpr (lt_of_le_of_lt hm Nat.lt_two_pow_self)
    have bl := sl.bits hn hm
    have bd := sd.bits hn hm
    have bg := sg.bits hn hm
    change (delimit (bitEncode (i.2.1.length, a)) ++ (delimit (bitEncode l) ++
      (delimit (bitEncode d) ++ bitEncode g))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    nlinarith
  · intro e he'
    obtain ⟨hu, hv, hne, hr⟩ := he.2 e he'
    refine ⟨hu, hv, hne, ?_⟩
    rintro ⟨f, hf', h₁, h₂⟩
    exact hr ((Prod.ext h₁ h₂ : f = (e.2, e.1)) ▸ hf')

private theorem sound {i : DominatingSetInstance} {c : Cert} (h : Accept (i, c)) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨hk, hkn, hak, he, hd, hg⟩ := h
  have hw := EdgesOK.sound (i := i) he
  exact ⟨⟨hw, hk, not_lt.mp hkn, Drawing.sound hg⟩, Omitted.sound hw (not_lt.mp hak) hd⟩

/-! ### From decoded predicates to the NP verifier -/

private theorem verifier : ∃ v : Word × Word → Bool, IsPolyTime v ∧
    ∀ x w, v (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (i, c) := by
  obtain ⟨t, ht, et⟩ := tests_accept
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hr := polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  have hd : PolyDecodable (DominatingSetInstance × Cert) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat))
      (polyDecodable_prod hp (polyDecodable_prod hr (polyDecodable_prod hr hr)))
  let check := fun z : Word => (bitDecode (α := DominatingSetInstance × Cert) z).isSome && t z
  have hc : IsPolyTime check := IsPolyTime.combine Bool.and
    (hd id ⟨Turing.idComputableInPolyTime bitEncode⟩) ht
  refine ⟨fun q => check (delimit q.1 ++ q.2), ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hc)
      fun ⟨x, w⟩ => ?_
    change check (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · simp only [check, Bool.and_eq_true, decode_pair_isSome (α := DominatingSetInstance) (β := Cert),
      undelimit_delimit, firstFrame_delimit, afterFrame_delimit, Option.isSome_some, true_and]
    constructor
    · rintro ⟨⟨hx, hw⟩, h⟩
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hx
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      exact ⟨i, c, hi, hc, (et (decodePack hi hc)).mp h⟩
    · rintro ⟨i, c, hi, hc, h⟩
      exact ⟨⟨Option.isSome_iff_exists.mpr ⟨_, hi⟩, Option.isSome_iff_exists.mpr ⟨_, hc⟩⟩,
        (et (decodePack hi hc)).mpr h⟩

/-- **DOMINATING SET on partial grid graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetPartialGrid_mem_NP :
    dominatingSetPartialGridDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, ev⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := DominatingSetInstance) x with
    | none => simp [dominatingSetPartialGridDec, hx] at h
    | some i =>
      simp only [dominatingSetPartialGridDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hlen, hcheck⟩ := complete hx h.1 h.2
      exact ⟨bitEncode c, by simpa using hlen,
        (ev _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hcheck⟩⟩
  · rintro ⟨w, -, h⟩
    obtain ⟨i, c, hi, -, hcheck⟩ := (ev _ _).mp h
    simpa only [dominatingSetPartialGridDec, hi, decide_eq_true_eq] using sound hcheck

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
