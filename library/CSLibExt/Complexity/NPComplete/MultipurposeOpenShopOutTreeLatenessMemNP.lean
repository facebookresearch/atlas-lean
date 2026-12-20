/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)
open MultipurposeFlowShopOutTreeLateness
  (MultipurposeFlowShopOutTreeLatenessInstance Job Stage ImmediatePredecessor WellFormed
    dueDate bound)

/-! ### Reading and testing fields of a decoded context

The raw maps are polynomial on *all* strings. Their specifications only require an answer
on successfully decoded contexts, not necessarily canonically encoded ones.
-/

private def Reads {Γ α : Type} [BitstringEncoding Γ] [BitstringEncoding α] (f : Γ → α) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests {Γ : Type} [BitstringEncoding Γ] (P : Γ → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ P x)

section
variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private theorem Reads.input : Reads (fun x : Γ => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (a : α) : Reads (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {f : Γ → α × β} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x h => (decode_pair_fields (e s x h)).1⟩

private theorem Reads.snd {f : Γ → α × β} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x h => (decode_pair_fields (e s x h)).2⟩

private theorem Reads.get {l : Γ → List α} {j : Γ → ℕ} (d : α) (hl : Reads l) (hj : Reads j) :
    Reads (fun x => (l x).getD (j x) d) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨t, ht, et⟩ := hj
  refine ⟨_, polyIte (polyFrameLt ht hr) (polyFrameAt ht hr) (polyConst (bitEncode d)), ?_⟩
  intro s x h
  have he : decodeNat (t s) = j x := Option.some.inj (et s x h)
  dsimp only
  rw [frameLt_decode (er s x h), ← he]
  by_cases hj' : decodeNat (t s) < (l x).length
  · simpa [hj', List.getD] using frameAt_decode (er s x h) hj'
  · simp [hj', List.getD]

private theorem Tests.and {P Q : Γ → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, hp, ep⟩ := hp
  obtain ⟨_, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun s x h => by simp [ep s x h, eq s x h]⟩

private theorem Tests.neg {P : Γ → Prop} (hp : Tests P) : Tests (fun x => ¬ P x) := by
  obtain ⟨_, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun s x h => by simp [← ep s x h]⟩

private theorem Tests.imp {P Q : Γ → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem pairDecodes {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, hs, ht]

private theorem Tests.all {l : Γ → List α} {P : Γ → α → Prop} (hl : Reads l)
    (hp : Tests (fun z : Γ × α => P z.1 z.2)) : Tests (fun x => ∀ a ∈ l x, P x a) := by
  classical
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨t, ht, et⟩ := hp
  refine ⟨_, polyAllF (P := fun u v => t (delimit u ++ v))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht)
    (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hr, ?_⟩
  intro s x h
  rw [allF_decode (Q := fun a => decide (P x a)) (er s x h)]
  · simp
  · intro b a ha
    exact Bool.eq_iff_iff.mpr (by simpa using et _ _ (pairDecodes h ha))

private theorem Tests.ex {l : Γ → List α} {P : Γ → α → Prop} (hl : Reads l)
    (hp : Tests (fun z : Γ × α => P z.1 z.2)) : Tests (fun x => ∃ a ∈ l x, P x a) := by
  simpa using (Tests.all (P := fun x a => ¬ P x a) hl hp.neg).neg

private theorem Tests.index {l : Γ → List α} {j : Γ → ℕ} (hj : Reads j) (hl : Reads l) :
    Tests (fun x => j x < (l x).length) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨t, ht, et⟩ := hj
  refine ⟨_, polyFrameLt ht hr, fun s x h => ?_⟩
  rw [frameLt_decode (er s x h), show decodeNat (t s) = j x from Option.some.inj (et s x h),
    decide_eq_true_eq]

private theorem Tests.count {l : Γ → List α} {j : Γ → ℕ} (hl : Reads l) (hj : Reads j) :
    Tests (fun x => (l x).length = j x) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨t, ht, et⟩ := hj
  refine ⟨_, polyFrameCountEq ht hr, fun s x h => ?_⟩
  rw [frameCountEq_decode (er s x h), show decodeNat (t s) = j x from Option.some.inj (et s x h),
    decide_eq_true_eq]

private theorem Tests.lt {a b : Γ → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x < b x) := by
  obtain ⟨r, hr, er⟩ := ha
  obtain ⟨t, ht, et⟩ := hb
  refine ⟨_, polyNatLt hr ht, fun s x h => ?_⟩
  rw [show decodeNat (r s) = a x from Option.some.inj (er s x h),
    show decodeNat (t s) = b x from Option.some.inj (et s x h), decide_eq_true_eq]

private theorem Tests.eq {a b : Γ → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x = b x) := by
  obtain ⟨r, hr, er⟩ := ha
  obtain ⟨t, ht, et⟩ := hb
  refine ⟨_, polyNatEq hr ht, fun s x h => ?_⟩
  rw [show decodeNat (r s) = a x from Option.some.inj (er s x h),
    show decodeNat (t s) = b x from Option.some.inj (et s x h), decide_eq_true_eq]

-- Select all three entries in a canonical SUBSET SUM instance. Normalizing each field
-- separately is essential: the input decoder accepts noncanonical naturals too.
private theorem Tests.sum {a b c d : Γ → ℕ} (ha : Reads a) (hb : Reads b) (hc : Reads c)
    (hd : Reads d) : Tests (fun x => a x + b x + c x = d x) := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  obtain ⟨w, hw, ew⟩ := hc
  obtain ⟨t, ht, et⟩ := hd
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (ht.comp hn) (polyPack (hu.comp hn) (polyPack (hv.comp hn)
    ((hw.comp hn).comp StreamScan.polyDelimit)))
  refine ⟨_, (StreamScan.polyPair hs (polyConst [true, true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck, fun s x h => ?_⟩
  have he := Cslib.Complexity.Karp.SSVerify.ssCheck_encode [a x, b x, c x] (d x)
    [true, true, true]
  simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] at he
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    show decodeNat (u s) = a x from Option.some.inj (eu s x h),
    show decodeNat (v s) = b x from Option.some.inj (ev s x h),
    show decodeNat (w s) = c x from Option.some.inj (ew s x h),
    show decodeNat (t s) = d x from Option.some.inj (et s x h)]
  simpa only [Nat.add_assoc] using he

end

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

section
variable {Γ α : Type} [BitstringEncoding Γ] [BitstringEncoding α]

private theorem Reads.lift {β : Type} [BitstringEncoding β] {f : Γ → α} (hf : Reads f) :
    Reads (fun z : Γ × β => f z.1) := by
  obtain ⟨_, hr, er⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun s x hs => er _ _ (decode_pair_fields hs).1⟩

private theorem Tests.mem {j : Γ → ℕ} {l : Γ → List ℕ} (hj : Reads j) (hl : Reads l) :
    Tests (fun x => j x ∈ l x) := by
  simpa using Tests.ex (P := fun x a => a = j x) hl (Tests.eq Reads.input.snd hj.lift)

private theorem Tests.setEq {l m : Γ → List ℕ} (hl : Reads l) (hm : Reads m) :
    Tests (fun x => (l x).toFinset = (m x).toFinset) := by
  have sub {a b : Γ → List ℕ} (ha : Reads a) (hb : Reads b) :
      Tests (fun x => (a x).toFinset ⊆ (b x).toFinset) := by
    simpa [Finset.subset_iff] using Tests.all (P := fun x j => j ∈ b x) ha
      (Tests.mem Reads.input.snd hb.lift)
  simpa only [le_antisymm_iff] using (sub hl hm).and (sub hm hl)

private theorem Tests.edge {i : Γ → Inst} {a b : Γ → ℕ} (hi : Reads i) (ha : Reads a)
    (hb : Reads b) : Tests (fun x => Edge (i x) (a x) (b x)) := by
  simpa [Edge, Prod.ext_iff] using Tests.ex
    (P := fun x e => e.1 = a x ∧ e.2 = b x) hi.snd.snd.snd.fst
    ((Tests.eq Reads.input.snd.fst ha.lift).and (Tests.eq Reads.input.snd.snd hb.lift))

private theorem Tests.each {p : Γ → List ℕ} {l : Γ → List α} {P : Γ → ℕ → Prop}
    (hp : Reads p) (hl : Reads l) (h : Tests (fun z : Γ × ℕ => P z.1 z.2)) :
    Tests (fun x => Each (p x) (l x) (P x)) :=
  Tests.all (P := fun x j => j < (l x).length → P x j) hp
    ((Tests.index Reads.input.snd hl.lift).imp h)

end

local macro "fields" : tactic => `(tactic|
  repeat' first
    | apply Tests.and | apply Tests.neg | apply Tests.imp | apply Tests.each
    | apply Tests.all | apply Tests.ex | apply Tests.edge | apply Tests.setEq | apply Tests.mem
    | apply Tests.count | apply Tests.index | apply Tests.sum | apply Tests.lt | apply Tests.eq
    | apply Reads.input | apply Reads.fst | apply Reads.snd | apply Reads.get | apply Reads.const)

private theorem poolTest : Tests (fun x : Inst × Cert => Pool x.1 x.2.1) := by
  unfold Pool
  fields

private theorem coversTest : Tests (fun x : Inst × Cert => Covers x.1 x.2) := by
  unfold Covers
  fields

private theorem validTest : Tests (fun x : Inst × Cert => Valid x.1 x.2.1) := by
  unfold Valid Parent
  fields

private theorem checkTest : Tests (fun x : Inst × Cert => Check x.1 x.2) := by
  refine poolTest.and (validTest.and (coversTest.and (Tests.and ?_ ?_)))
  · unfold Local
    fields
  · unfold Compatible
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

private theorem size_first {α : Type} [BitstringEncoding α] {x : Bits} {n : ℕ} {a : α}
    (h : bitDecode x = some (n, a)) : n.size ≤ x.length := by
  obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts h
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat p = n from Option.some.inj hp] at hs
  rw [List.length_append, length_delimit]
  omega

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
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

private theorem row_length {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1} (q : Job i × Stage i)
    (h : Local i (entry i σ a q)) :
    (bitEncode (entry i σ a q)).length ≤ 15 * (x.length + 1) + 7 := by
  obtain ⟨hn, hr, hm, hd⟩ := input_bounds hx
  have hsize {n : ℕ} (h : n < x.length) : n.size ≤ x.length :=
    Nat.size_le.mpr (h.trans (Nat.lt_two_pow_self))
  have hj := hsize (q.1.isLt.trans_le hn)
  have hs := hsize (q.2.isLt.trans_le hr)
  have ha := (Nat.size_le_size (a q.1 q.2).isLt.le).trans hm
  have hl := (Nat.size_le_size h.2.2.2.le).trans (hd q.1)
  have ht := (Nat.size_le_size (show σ q.1 q.2 ≤ (entry i σ a q).2.2.1 by
    simp only [entry]; omega)).trans hl
  have he (e : Row) : bitEncode e =
      delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++ bitEncode e.2.2) := rfl
  specialize hd q.1
  rw [he]
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
    entry] at hl ⊢
  omega

private theorem rows_length (l : List Row) (b : ℕ) (h : ∀ e ∈ l, (bitEncode e).length ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => simp; rfl
  | cons e l ih =>
    have := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have he := h e List.mem_cons_self
    change (delimit (bitEncode e) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
    omega

private theorem certificate_length {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1}
    (hc : Check i (certificate i σ a)) :
    (bitEncode (certificate i σ a)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hr, _, _⟩ := input_bounds hx
  let c := certificate i σ a
  have hp : c.1.length ≤ x.length + 1 := by simp [c, certificate, hn, hr]
  have hpool := bounded_nat_list_encode_length_le c.1 (x.length + 1) hp
    (fun _ h => (List.mem_range.mp h).trans_le (Nat.succ_le_succ (max_le hn hr)))
  have hrows := rows_length c.2 (15 * (x.length + 1) + 7) (fun e he => by
    have hl := hc.2.2.2.1 e he
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
    exact row_length hx q hl)
  have hcount : c.2.length ≤ x.length * x.length := by
    simpa [c, certificate, Job, Stage] using Nat.mul_le_mul hn hr
  have hle := hrows.trans (Nat.mul_le_mul_right _ hcount)
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  ring_nf at hpool hle ⊢
  omega

/-! ### Verification on arbitrary bitstrings -/

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨r, hr, er⟩ := checkTest
  let v (q : Bits × Bits) := (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && r (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        (polyDecodable_prod (polyDecodable_list hp)
          (polyDecodable_prod (polyDecodable_list hp) hp)))
    have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp)))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hv := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hr)
    refine polyFromRaw hv ?_
    rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := Inst) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, er _ _ (pairDecodes hx hw)]

/-- **`OMPM|outtree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopOutTreeLateness_mem_NP :
    multipurposeOpenShopOutTreeLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, ev⟩ := verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [multipurposeOpenShopOutTreeLatenessDec, hx]
    | some i =>
      simp only [multipurposeOpenShopOutTreeLatenessDec, hx, decide_eq_true_eq]
      rintro ⟨hw, σ, a, hs, hl⟩
      have hc := complete hw hs hl
      refine ⟨bitEncode (certificate i σ a), by simpa using certificate_length hx hc, ?_⟩
      exact (ev _ _).mpr ⟨_, _, hx, bitDecode_bitEncode _, hc⟩
  · rintro ⟨w, _, h⟩
    obtain ⟨i, c, hx, _, hc⟩ := (ev x w).mp h
    simpa [multipurposeOpenShopOutTreeLatenessDec, hx] using sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
