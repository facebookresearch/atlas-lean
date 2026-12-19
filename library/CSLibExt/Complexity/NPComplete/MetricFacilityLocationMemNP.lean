/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricFacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm

/-!
# NP membership for metric facility location

The assignment determines which facilities to open: discard all unused ones. The certificate
also lists the indices of the locations, the fees charged in candidate order (zero for unused
facilities), and the demand-weighted service costs in location order. The verifier checks the
lists pointwise and obtains their sums from the PARTITION reduction. All loops run over framed
lists, never up to an unchecked binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Bits := List Bool

/-! ### Interpreting the verifier on arbitrary decodable payloads

`Reads` tracks a field by its decoded value, not by its choice of encoding. `Tests` tracks
predicates in the same way. Inside a list loop the context is paired with the current element.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s a, bitDecode s = some a → (t s = true ↔ P a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem Reads.up {f : A → B} (h : Reads f) : Reads fun p : A × C => f p.1 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun s p hs => e _ _ (decode_pair_fields hs).1⟩

private theorem Reads.get {f : A → List B} {j : A → ℕ} (h : Reads f) (k : Reads j) (d : B) :
    Reads fun a => (f a).getD (j a) d := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, g⟩ := k
  refine ⟨_, polyIte (polyFrameLt hu hr) (polyFrameAt hu hr) (polyConst (bitEncode d)), ?_⟩
  intro s a hs
  have hj : decodeNat (u s) = j a := Option.some.inj (g s a hs)
  simp only [frameLt_decode (e s a hs), ← hj, decide_eq_true_eq]
  split
  · next hl => rw [List.getD_eq_getElem _ _ hl]; exact frameAt_decode (e s a hs) hl
  · next hl => rw [List.getD_eq_default _ _ (le_of_not_gt hl), bitDecode_bitEncode]

private theorem Reads.sum {f : A → List ℕ} (h : Reads f) : Reads fun a => (f a).sum := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, (hr.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro s a hs
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e s a hs,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

variable {f g : A → ℕ} {P Q : A → Prop}

private theorem Reads.add (h : Reads f) (k : Reads g) : Reads fun a => f a + g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyEncodeAdd hr hu, fun s a hs => ?_⟩
  rw [show decodeNat (r s) = f a from Option.some.inj (e s a hs),
    show decodeNat (u s) = g a from Option.some.inj (d s a hs)]
  exact bitDecode_bitEncode _

private theorem Reads.mul (h : Reads f) (k : Reads g) : Reads fun a => f a * g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyEncodeMul hr hu, fun s a hs => ?_⟩
  rw [show decodeNat (r s) = f a from Option.some.inj (e s a hs),
    show decodeNat (u s) = g a from Option.some.inj (d s a hs)]
  exact bitDecode_bitEncode _

private theorem Reads.eq (h : Reads f) (k : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyNatEq hr hu, fun s a hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f a from Option.some.inj (e s a hs),
    show decodeNat (u s) = g a from Option.some.inj (d s a hs)]

private theorem Reads.lt (h : Reads f) (k : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyNatLt hr hu, fun s a hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r s) = f a from Option.some.inj (e s a hs),
    show decodeNat (u s) = g a from Option.some.inj (d s a hs)]

private theorem Reads.len {l : A → List B} (h : Reads l) (k : Reads f) :
    Tests fun a => (l a).length = f a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyFrameCountEq hu hr, fun s a hs => ?_⟩
  rw [frameCountEq_decode (e s a hs), decide_eq_true_eq,
    show decodeNat (u s) = f a from Option.some.inj (d s a hs)]

private theorem Reads.inBounds {l : A → List B} (h : Reads l) (k : Reads f) :
    Tests fun a => f a < (l a).length := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyFrameLt hu hr, fun s a hs => ?_⟩
  rw [frameLt_decode (e s a hs), decide_eq_true_eq,
    show decodeNat (u s) = f a from Option.some.inj (d s a hs)]

private theorem Tests.congr (h : Tests P) (e : ∀ a, P a ↔ Q a) : Tests Q :=
  (funext fun a => propext (e a)) ▸ h

private theorem Tests.and (h : Tests P) (k : Tests Q) : Tests fun a => P a ∧ Q a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  exact ⟨_, combine Bool.and hr hu, fun s a hs => by simp [e s a hs, d s a hs]⟩

private theorem Tests.neg (h : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun s a hs => by simp [← e s a hs]⟩

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests fun a => P a → Q a :=
  (h.and k.neg).neg.congr fun _ => by simp

private theorem Reads.le (h : Reads f) (k : Reads g) : Tests fun a => f a ≤ g a :=
  (k.lt h).neg.congr fun _ => not_lt

private theorem Tests.choose [∀ a, Decidable (P a)] (h : Tests P) (k : Reads f) :
    Reads fun a => if P a then f a else 0 := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨r, hr, d⟩ := k
  refine ⟨_, polyIte ht hr (polyConst (bitEncode (0 : ℕ))), fun s a hs => ?_⟩
  simp only [e s a hs]
  split
  · exact d s a hs
  · exact bitDecode_bitEncode _

private theorem Reads.all {l : A → List B} {R : A → B → Prop} (h : Reads l)
    (k : Tests fun p : A × B => R p.1 p.2) : Tests fun a => ∀ b ∈ l a, R a b := by
  classical
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht, d⟩ := k
  refine ⟨_, polyAllF (P := fun c b => t (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) (polyDecode polyEncode) hr, ?_⟩
  intro s a hs
  rw [allF_decode (Q := fun b => decide (R a b)) (e s a hs) ?_]
  · simp
  intro w b hb
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact d _ (a, b) (by simp [bitDecode_prod_eq, hs, hb])

private theorem Reads.any {l : A → List B} {R : A → B → Prop} (h : Reads l)
    (k : Tests fun p : A × B => R p.1 p.2) : Tests fun a => ∃ b ∈ l a, R a b :=
  (h.all (R := fun a b => ¬ R a b) k.neg).neg.congr fun _ => by simp

private theorem Reads.mapEq {l : A → List B} {v : A → List ℕ} {F : A → B → ℕ}
    (h : Reads l) (k : Reads v) (m : Reads fun p : A × B => F p.1 p.2) :
    Tests fun a => v a = (l a).map (F a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  obtain ⟨w, hw, z⟩ := m
  refine ⟨_, polyAll2 (P := fun c b y => decide (decodeNat y = decodeNat (w (delimit c ++ b))))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame)
      ((polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp hw))
    (polyDecode polyEncode) hr hu, ?_⟩
  intro s a hs
  rw [all2_decode (Q := fun b y => decide (y = F a b)) (e s a hs) (d s a hs) ?_]
  · dsimp only
    generalize l a = xs, v a = ys
    induction xs generalizing ys with
    | nil => cases ys <;> simp
    | cons b xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        specialize ih ys
        simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
          List.map_cons, List.cons.injEq, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
        exact ⟨fun h => ⟨h.2.1, ih.mp ⟨h.1, h.2.2⟩⟩, fun h =>
          ⟨(ih.mpr h.2).1, h.1, (ih.mpr h.2).2⟩⟩
  intro x y b n hb hn
  have he : decodeNat (w (delimit s ++ x)) = F a b :=
    Option.some.inj (z _ (a, b) (by simp [bitDecode_prod_eq, hs, hb]))
  rw [he, show decodeNat y = n from Option.some.inj hn]

end

/-! ### Bounded index sets and metric checks -/

private abbrev Inst := MetricFacilityLocationInstance
private abbrev Sites := List (ℕ × ℕ)
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Input := Inst × Cert

-- An explicit index list avoids iterating up to the value of a malformed binary dimension.
private theorem range_iff (r : List ℕ) (n : ℕ) :
    (r.length = n ∧ r.getD 0 0 = 0 ∧
      ∀ v ∈ r, v + 1 < n → r.getD (v + 1) 0 = v + 1) ↔ r = List.range n := by
  constructor
  · rintro ⟨hl, h0, hs⟩
    have hi (j : ℕ) (hj : j < r.length) : r[j] = j := by
      induction j with
      | zero => rwa [List.getD_eq_getElem _ _ hj] at h0
      | succ j ih =>
        have hm := List.getElem_mem (l := r) (n := j) (by omega)
        rw [ih (by omega)] at hm
        simpa only [List.getD_eq_getElem _ _ hj] using hs j hm (by omega)
    exact List.ext_getElem (by simpa using hl) fun i h _ => by simp [hi i h]
  · rintro rfl
    refine ⟨List.length_range, ?_, fun v _ hv => ?_⟩
    · cases n <;> simp [List.getD]
    · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_range]

private theorem testsRange : Tests fun x : Input => x.2.1 = List.range x.1.1 := by
  have r := (Reads.input (A := Input)).snd.fst
  have n := (Reads.input (A := Input)).fst.fst
  have step : Tests fun x : Input => ∀ v ∈ x.2.1, v + 1 < x.1.1 →
      x.2.1.getD (v + 1) 0 = v + 1 := by
    apply r.all
    have next := (Reads.input (A := Input × ℕ)).snd.add (.const 1)
    exact (next.lt n.up).imp ((r.up.get next 0).eq next)
  exact ((r.len n).and (((r.get (.const 0) 0).eq (.const 0)).and step)).congr
    fun _ => range_iff _ _

private def Unique (s : Sites) (r : List ℕ) (n : ℕ) : Prop :=
  ¬ n < s.length ∧ ∀ u ∈ r, ∀ v ∈ r, u < s.length → v < s.length →
    (s.getD u (0, 0)).1 = (s.getD v (0, 0)).1 → u = v

private theorem unique_iff (s : Sites) (n : ℕ) (hb : ∀ p ∈ s, p.1 < n) :
    Unique s (List.range n) n ↔ (s.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨hl, hi⟩
    rw [List.nodup_iff_injective_getElem]
    intro u v he
    have hu : u.val < s.length := by simpa using u.isLt
    have hv : v.val < s.length := by simpa using v.isLt
    apply Fin.ext
    apply hi _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) hu hv
    simpa only [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv,
      List.getElem_map] using he
  · intro h
    have hsub : s.map Prod.fst ⊆ List.range n := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (hb p hp)
    refine ⟨not_lt.mpr (by simpa using (h.subperm hsub).length_le), ?_⟩
    intro u _ v _ hu hv he
    have hu' : u < (s.map Prod.fst).length := by simpa using hu
    have hv' : v < (s.map Prod.fst).length := by simpa using hv
    apply (h.getElem_inj_iff (hi := hu') (hj := hv')).mp
    simpa only [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv,
      List.getElem_map] using he

private theorem testsUnique : Tests fun x : Input => Unique x.1.2.2.1 x.2.1 x.1.1 := by
  have i := (Reads.input (A := Input)).fst
  have r := (Reads.input (A := Input)).snd.fst
  have s := i.snd.snd.fst
  unfold Unique
  refine (s.inBounds i.fst).neg.and ?_
  apply r.all
  apply r.up.all
  have p := Reads.input (A := (Input × ℕ) × ℕ)
  have u := p.fst.snd
  have v := p.snd
  have t := p.fst.fst.fst.snd.snd.fst
  exact (t.inBounds u).imp ((t.inBounds v).imp
    (((t.get u (0, 0)).fst.eq (t.get v (0, 0)).fst).imp (u.eq v)))

private def Geometry (i : Inst) (r : List ℕ) : Prop :=
  (∀ u ∈ r, ∀ v ∈ r, cost i u v = 0 ↔ u = v) ∧
  (∀ u ∈ r, ∀ v ∈ r, cost i u v = cost i v u) ∧
  (∀ u ∈ r, ∀ v ∈ r, ∀ w ∈ r, cost i u w ≤ cost i u v + cost i v w)

private theorem Reads.costAt {A : Type} [BitstringEncoding A] {i : A → Inst} {u v : A → ℕ}
    (h : Reads i) (a : Reads u) (b : Reads v) : Reads fun x => cost (i x) (u x) (v x) :=
  (h.snd.fst.get a []).get b 0

private theorem testsGeometry : Tests fun x : Input => Geometry x.1 x.2.1 := by
  have r := (Reads.input (A := Input)).snd.fst
  have p := Reads.input (A := (Input × ℕ) × ℕ)
  have i := p.fst.fst.fst
  have u := p.fst.snd
  have v := p.snd
  have c := i.costAt u v
  unfold Geometry
  refine Tests.and ?_ (Tests.and ?_ ?_)
  · apply r.all
    apply r.up.all
    have h := c.eq (.const 0)
    have k := u.eq v
    exact ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm
  · apply r.all
    apply r.up.all
    exact c.eq (i.costAt v u)
  · apply r.all
    apply r.up.all
    apply r.up.up.all
    have w := (Reads.input (A := ((Input × ℕ) × ℕ) × ℕ)).snd
    exact (i.up.costAt u.up w).le (c.up.add (i.up.costAt v.up w))

private def Shape (i : Inst) (r : List ℕ) : Prop :=
  i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧ Geometry i r ∧
    (∀ p ∈ i.2.2.1, p.1 < i.1) ∧ Unique i.2.2.1 r i.1 ∧
    i.2.2.2.1.length = i.1 ∧ 0 < i.2.2.2.2

private theorem shape_iff (i : Inst) : Shape i (List.range i.1) ↔ WellFormed i := by
  simp only [Shape, Geometry, List.mem_range, WellFormed]
  have h := unique_iff i.2.2.1 i.1
  tauto

private theorem testsShape : Tests fun x : Input => Shape x.1 x.2.1 := by
  have i := (Reads.input (A := Input)).fst
  have m := i.snd.fst
  have s := i.snd.snd.fst
  have t := i.snd.snd.snd
  unfold Shape
  refine (m.len i.fst).and (Tests.and ?_ (testsGeometry.and (Tests.and ?_
    (testsUnique.and ((t.fst.len i.fst).and ((Reads.const 0).lt t.snd))))))
  · apply m.all
    exact Reads.input.snd.len i.fst.up
  · apply s.all
    exact Reads.input.snd.fst.lt i.fst.up

/-! ### Accounting for exactly the facilities used -/

private def fee (a : List ℕ) (p : ℕ × ℕ) : ℕ := if p.1 ∈ a then p.2 else 0

private def service (i : Inst) (a : List ℕ) (v : ℕ) : ℕ :=
  i.2.2.2.1.getD v 0 * cost i (a.getD v 0) v

private def Valid (i : Inst) (c : Cert) : Prop :=
  c.1 = List.range i.1 ∧ Shape i c.1 ∧ c.2.1.length = i.1 ∧
    (∀ u ∈ c.2.1, ∃ p ∈ i.2.2.1, p.1 = u) ∧
    c.2.2.1 = i.2.2.1.map (fee c.2.1) ∧ c.2.2.2 = c.1.map (service i c.2.1) ∧
    c.2.2.1.sum + c.2.2.2.sum ≤ i.2.2.2.2

private theorem testsValid : Tests fun x : Input => Valid x.1 x.2 := by
  have i := (Reads.input (A := Input)).fst
  have c := (Reads.input (A := Input)).snd
  have s := i.snd.snd.fst
  have a := c.snd.fst
  have b := c.snd.snd.fst
  have d := c.snd.snd.snd
  unfold Valid
  refine testsRange.and (testsShape.and ((a.len i.fst).and (Tests.and ?_
    (Tests.and ?_ (Tests.and ?_ ((b.sum.add d.sum).le i.snd.snd.snd.snd))))))
  · apply a.all
    apply s.up.any
    have p := Reads.input (A := (Input × ℕ) × (ℕ × ℕ))
    exact p.snd.fst.eq p.fst.snd
  · apply s.mapEq b (F := fun x => fee x.2.2.1)
    have used : Tests fun x : Input × (ℕ × ℕ) => x.2.1 ∈ x.1.2.2.1 := by
      have p := Reads.input (A := (Input × (ℕ × ℕ)) × ℕ)
      exact (a.up.any (R := fun x v => x.2.1 = v) (p.fst.snd.fst.eq p.snd)).congr
        fun _ => by simp
    exact used.choose Reads.input.snd.snd
  · apply c.fst.mapEq d (F := fun x => service x.1 x.2.2.1)
    have v := (Reads.input (A := Input × ℕ)).snd
    exact (i.snd.snd.snd.fst.up.get v 0).mul (i.up.costAt (a.up.get v 0) v)

private def usedSites (s : Sites) (a : List ℕ) := s.filter fun p => decide (p.1 ∈ a)

private theorem fees_eq (s : Sites) (a : List ℕ) :
    (s.map (fee a)).sum = ((usedSites s a).map Prod.snd).sum := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    unfold usedSites at *
    by_cases h : p.1 ∈ a <;> simp [fee, h, ← ih]

-- Since locations do not repeat, every used candidate is the very pair in the feasible sublist.
private theorem fees_le {s t : Sites} {a : List ℕ} (hd : (s.map Prod.fst).Nodup)
    (ht : t.Sublist s) (ha : a ⊆ t.map Prod.fst) :
    (s.map (fee a)).sum ≤ (t.map Prod.snd).sum := by
  rw [fees_eq]
  have hs : usedSites s a ⊆ t := by
    intro p hp
    obtain ⟨hps, hu⟩ := List.mem_filter.mp hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (ha (of_decide_eq_true hu))
    exact List.inj_on_of_nodup_map hd (ht.subset hq) hps he ▸ hq
  have nd : (usedSites s a).Nodup := (List.Nodup.of_map _ hd).filter _
  obtain ⟨l, hl, hsub⟩ := List.subperm_iff.mp (nd.subperm hs)
  rw [← (hl.map Prod.snd).sum_eq]
  exact (hsub.map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ MetricFacilityLocationFeasible i := by
  obtain ⟨r, a, b, d⟩ := c
  simp only [Valid] at h
  obtain ⟨rfl, hw, hl, ha, rfl, rfl, hk⟩ := h
  refine ⟨(shape_iff i).mp hw, usedSites i.2.2.1 a, List.filter_sublist, a, hl, ?_, ?_⟩
  · intro v hv
    have hm : a.getD v 0 ∈ a := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    obtain ⟨p, hp, he⟩ := ha _ hm
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (he.symm ▸ hm)⟩, he⟩
  · rw [fees_eq] at hk
    exact hk

private theorem complete {i : Inst} (hw : WellFormed i) (hf : MetricFacilityLocationFeasible i) :
    ∃ c, Valid i c := by
  obtain ⟨t, ht, a, hl, ha, hk⟩ := hf
  have hs : a ⊆ t.map Prod.fst := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hu
    simpa only [List.getD_eq_getElem _ _ hv] using ha v (by omega)
  have hd := hw.2.2.2.2.2.1
  refine ⟨(List.range i.1, a, i.2.2.1.map (fee a), (List.range i.1).map (service i a)),
    rfl, (shape_iff i).mpr hw, hl, ?_, rfl, rfl, ?_⟩
  · intro u hu
    exact List.mem_map.mp ((ht.map Prod.fst).subset (hs hu))
  · exact (Nat.add_le_add_right (fees_le hd ht hs) _).trans hk

/-! ### Certificate size and the verifier on bit strings -/

-- A successful check bounds each individual charge by the budget. Only the size of the
-- budget, not its value, enters the bound on the two charge lists.
private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) {c : Cert}
    (h : Valid i c) : (bitEncode c).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨r, a, b, d⟩ := c
  simp only [Valid] at h
  obtain ⟨hr, hw, hl, ha, hb, hd, hk⟩ := h
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le hx
  have hrlen : r.length = i.1 := by rw [hr, List.length_range]
  have hs : i.2.2.1.length ≤ i.1 := le_of_not_gt hw.2.2.2.2.1.1
  have hv : ∀ u ∈ a, u < x.length := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := ha u hu
    exact (hw.2.2.2.1 p hp).trans_le hn
  have h₁ := bounded_nat_list_encode_length_le r x.length (hrlen.trans_le hn)
    (by rw [hr]; exact fun _ h => (List.mem_range.mp h).trans_le hn)
  have h₂ := bounded_nat_list_encode_length_le a x.length (hl.trans_le hn) hv
  let k := afterFrame (afterFrame (afterFrame (afterFrame x)))
  have he : decodeNat k = i.2.2.2.2 := Option.some.inj
    (decode_pair_fields (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2).2
  have hsize : i.2.2.2.2.size ≤ x.length + 1 := by
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le k).trans
    exact Nat.add_le_add_right ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le x)))) 1
  have charges (l : List ℕ) (hlen : l.length ≤ i.1) (ht : l.sum ≤ i.2.2.2.2) :
      (bitEncode l).length ≤ x.length * (2 * (x.length + 1) + 1) := by
    refine (list_nat_encode_length_le l (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hlen.trans hn))
    exact fun _ hm => (Nat.size_le_size ((List.le_sum_of_mem hm).trans ht)).trans hsize
  have h₃ := charges b (by rw [hb, List.length_map]; exact hs) (by omega)
  have h₄ := charges d (by rw [hd, List.length_map, hrlen]) (by omega)
  change (delimit (bitEncode r) ++ (delimit (bitEncode a) ++
    (delimit (bitEncode b) ++ bitEncode d))).length ≤ _
  simp only [List.length_append, length_delimit]
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  obtain ⟨t, ht, et⟩ := testsValid
  have l := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list l)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) (polyDecodable_prod l polyDecodable_nat)))
  have hc : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l
    (polyDecodable_prod l l))
  let V := fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp hu
    have w := polyAfterFrame.comp hu
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w))
      ((polyPack x w).comp ht))
    intro q
    rw [show bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 from rfl]
    simp [Function.comp_apply, unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := Inst) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have e := et (delimit x ++ w) (i, c) (by rw [bitDecode_prod_eq]; simp [hx, hw])
        simpa [V, hx, hw] using e

/-- **METRIC FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricFacilityLocation_mem_NP :
    metricFacilityLocationDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hv, he⟩ := verifier
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [metricFacilityLocationDec, hx, he]
  | some i =>
    simp only [metricFacilityLocationDec, hx, decide_eq_true_eq, he]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hc, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, _, j, c, hj, _, hc⟩
      obtain rfl := Option.some.inj hj
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
