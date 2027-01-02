/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PowerDominatingSetDefs
import CSLibExt.Complexity.NPComplete.DominatingSet.Hardness
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Enum

/-!
# POWER DOMINATING SET is NP-complete

The certificate lists the vertices outside the chosen set, each with its observation rank.
Isolated vertices belong to the chosen set and need no entries, even when the vertex count
is large in comparison with the length of the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Rows := List (ℕ × ℕ)
private abbrev Bits := List Bool

private def ends (E : Rows) := E.map Prod.fst ++ E.map Prod.snd

private def Linked (E : Rows) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

-- Each listed vertex has either a chosen neighbour or a propagating neighbour whose
-- other neighbours, like the propagating neighbour itself, are chosen or of lower rank.
private def Valid (i : PowerDominatingSetInstance) (c : Rows) : Prop :=
  WellFormed i ∧ i.1 ≤ i.2.2 + c.length ∧ (c.map Prod.fst).Nodup ∧
    ∀ p ∈ c, ∃ u ∈ ends i.2.1, Linked i.2.1 u p.1 ∧
      ((∀ q ∈ c, u ≠ q.1) ∨ ∀ q ∈ c,
        (u = q.1 ∨ (q.1 ≠ p.1 ∧ Linked i.2.1 u q.1)) → q.2 < p.2)

private def simple (i : PowerDominatingSetInstance) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (fun e => decide
    (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)) && decide (0 < i.2.2)

private theorem simple_iff (i : PowerDominatingSetInstance) : simple i = true ↔ WellFormed i := by
  simp only [simple, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

private def check (p : PowerDominatingSetInstance × Rows) : Bool :=
  let (i, c) := p
  simple i && decide (i.1 ≤ i.2.2 + c.length) && decide (c.map Prod.fst).Nodup &&
    c.all fun v => (ends i.2.1).any fun u =>
      decide ((u, v.1) ∈ i.2.1 ∨ (v.1, u) ∈ i.2.1) &&
      (c.all (fun q => decide (u ≠ q.1)) || c.all fun q => decide
        ((u = q.1 ∨ (q.1 ≠ v.1 ∧ ((u, q.1) ∈ i.2.1 ∨ (q.1, u) ∈ i.2.1))) → q.2 < v.2))

private theorem check_iff (p : PowerDominatingSetInstance × Rows) :
    check p = true ↔ Valid p.1 p.2 := by
  simp only [check, Valid, Linked, simple_iff, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, and_assoc]

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (delimit p.1 ++ p.2)).elim false check

/-! ### Polynomial-time bounded quantification on the decoded lists -/

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

open Classical in
private def Fast (P : α → Prop) : Prop := PolyRaw fun x => decide (P x)

private theorem Fast.test {P : α → Prop} (h : Fast P) {f : α → Bool}
    (he : ∀ x, f x = true ↔ P x) : PolyRaw f := by
  classical
  unfold Fast at h
  exact h.congr fun x => by rw [Bool.eq_iff_iff, decide_eq_true_eq, he]

private theorem Fast.iff {P Q : α → Prop} (hp : Fast P) (h : ∀ x, P x ↔ Q x) : Fast Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ hp

private theorem Fast.and {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun x => P x ∧ Q x) := by
  unfold Fast at *
  exact (PolyRaw.boolOp Bool.and hp hq).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Fast.not {P : α → Prop} (hp : Fast P) : Fast (fun x => ¬P x) := by
  unfold Fast at *
  exact (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Fast.or {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun x => P x ∨ Q x) := by
  unfold Fast at *
  exact (PolyRaw.boolOp Bool.or hp hq).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Fast.imp {P Q : α → Prop} (hp : Fast P) (hq : Fast Q) :
    Fast (fun x => P x → Q x) := (hp.not.or hq).iff fun _ => or_iff_not_imp_left.trans (by simp)

private theorem fastLt {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Fast (fun x => a x < b x) := by
  unfold Fast
  exact ((ha.pair hb).comp PolyRaw.natLt).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem fastEq {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    Fast (fun x => a x = b x) := by
  unfold Fast
  exact ((ha.pair hb).comp PolyRaw.natEq).congr fun _ => by rw [Bool.eq_iff_iff]; simp

private theorem rawAdd {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => a x + b x) := by
  obtain ⟨A, hA, ea⟩ := ha
  obtain ⟨B, hB, eb⟩ := hb
  exact ⟨_, polyEncodeAdd hA hB, fun x => by simp [ea, eb]⟩

private theorem fastEx {l : α → List β} {P : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast (fun p : α × β => P p.1 p.2)) : Fast (fun x => ∃ b ∈ l x, P x b) := by
  classical
  have h := PolyRaw.listFlatMap (f := fun x b => if decide (P x b) then [true] else [])
    hl (PolyRaw.ite hp (PolyRaw.const _) PolyRaw.nil)
  refine (fastLt (PolyRaw.const 0) (h.comp PolyRaw.length)).iff fun x => ?_
  rw [List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨_, b, hb, h⟩
    by_cases e : P x b
    · exact ⟨b, hb, e⟩
    · simp [e] at h
  · rintro ⟨b, hb, he⟩
    exact ⟨true, b, hb, by simp [he]⟩

private theorem fastAll {l : α → List β} {P : α → β → Prop} (hl : PolyRaw l)
    (hp : Fast (fun p : α × β => P p.1 p.2)) : Fast (fun x => ∀ b ∈ l x, P x b) :=
  (fastEx (P := fun x b => ¬P x b) hl hp.not).not.iff fun _ => by simp

private theorem fastNodup {l : α → List β} (hl : PolyRaw l)
    (he : Fast (fun q : β × β => q.1 = q.2)) : Fast (fun x => (l x).Nodup) := by
  suffices h : Fast (fun x => ∀ a ∈ (l x).zipIdx, ∀ b ∈ (l x).zipIdx,
      a.1 = b.1 → a.2 = b.2) by
    refine h.iff fun x => ?_
    simp only [List.forall_mem_zipIdx', List.nodup_iff_injective_getElem, Function.Injective]
    exact ⟨fun h i j e => Fin.ext (h _ i.isLt _ j.isLt e), fun h i hi j hj e =>
      congrArg Fin.val (@h ⟨i, hi⟩ ⟨j, hj⟩ e)⟩
  apply fastAll (hl.comp PolyRaw.zipIdx)
  apply fastAll (PolyRaw.fst.comp (hl.comp PolyRaw.zipIdx))
  have a : PolyRaw (fun q : (α × (β × ℕ)) × (β × ℕ) => q.1.2) := PolyRaw.fst.comp PolyRaw.snd
  apply Fast.imp _ (fastEq (a.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.snd))
  unfold Fast at *
  exact ((a.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)).comp he

private theorem pairEqFast : Fast (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1 = p.2) := by
  refine (Fast.and (fastEq (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst))
    (fastEq (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.snd))).iff ?_
  exact fun _ => Prod.ext_iff.symm

private theorem edgeFast {l : α → Rows} {a b : α → ℕ} (hl : PolyRaw l)
    (ha : PolyRaw a) (hb : PolyRaw b) : Fast (fun x => (a x, b x) ∈ l x) := by
  have h : Fast (fun x => ∃ e ∈ l x, a x = e.1 ∧ b x = e.2) := by
    apply fastEx hl
    exact (fastEq (PolyRaw.fst.comp ha) (PolyRaw.snd.comp PolyRaw.fst)).and
      (fastEq (PolyRaw.fst.comp hb) (PolyRaw.snd.comp PolyRaw.snd))
  refine h.iff fun x => ⟨?_, fun e => ⟨_, e, rfl, rfl⟩⟩
  rintro ⟨e, h', he⟩
  rwa [show (a x, b x) = e from Prod.ext he.1 he.2]

private theorem linkedFast {l : α → Rows} {a b : α → ℕ} (hl : PolyRaw l)
    (ha : PolyRaw a) (hb : PolyRaw b) : Fast (fun x => Linked (l x) (a x) (b x)) :=
  (edgeFast hl ha hb).or (edgeFast hl hb ha)

private theorem rawEnds : PolyRaw ends :=
  (PolyRaw.listMap (f := fun _ (p : ℕ × ℕ) => p.1) (PolyRaw.id (α := Rows))
    (PolyRaw.snd.comp PolyRaw.fst)).append
    (PolyRaw.listMap (f := fun _ (p : ℕ × ℕ) => p.2) PolyRaw.id (PolyRaw.snd.comp PolyRaw.snd))

end

private theorem simpleFast : Fast WellFormed := by
  have he : PolyRaw (fun i : PowerDominatingSetInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  unfold WellFormed
  apply Fast.and _ (fastLt (PolyRaw.const 0) (PolyRaw.snd.comp PolyRaw.snd))
  apply Fast.and (fastNodup he pairEqFast)
  apply fastAll he
  have hn : PolyRaw (fun p : PowerDominatingSetInstance × (ℕ × ℕ) => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have hu : PolyRaw (fun p : PowerDominatingSetInstance × (ℕ × ℕ) => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hv : PolyRaw (fun p : PowerDominatingSetInstance × (ℕ × ℕ) => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  exact (fastLt hu hn).and ((fastLt hv hn).and ((fastEq hu hv).not.and
    (edgeFast (PolyRaw.fst.comp he) hv hu).not))

private theorem polyCheck : PolyRaw check := by
  refine Fast.test (P := fun p => Valid p.1 p.2) ?_ check_iff
  have hi : PolyRaw (fun p : PowerDominatingSetInstance × Rows => p.1) := PolyRaw.fst
  have hc : PolyRaw (fun p : PowerDominatingSetInstance × Rows => p.2) := PolyRaw.snd
  have he := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have hk := (hi.comp PolyRaw.snd).comp PolyRaw.snd
  unfold Valid
  have hw : Fast (fun p : PowerDominatingSetInstance × Rows => WellFormed p.1) :=
    hi.comp simpleFast
  apply Fast.and hw
  have hle : Fast (fun p : PowerDominatingSetInstance × Rows => p.1.1 ≤ p.1.2.2 + p.2.length) :=
    (fastLt (rawAdd hk (hc.comp PolyRaw.length)) (hi.comp PolyRaw.fst)).not.iff fun _ => not_lt
  apply Fast.and hle
  apply Fast.and (fastNodup (PolyRaw.listMap (f := fun _ (q : ℕ × ℕ) => q.1) hc
    (PolyRaw.snd.comp PolyRaw.fst)) (fastEq PolyRaw.fst PolyRaw.snd))
  apply fastAll hc
  apply fastEx (PolyRaw.fst.comp (he.comp rawEnds))
  let A := ((PowerDominatingSetInstance × Rows) × (ℕ × ℕ)) × ℕ
  have hv : PolyRaw (fun x : A => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hu : PolyRaw (fun x : A => x.2) := PolyRaw.snd
  have hE := (PolyRaw.fst.comp PolyRaw.fst).comp he (α := A)
  have hC := (PolyRaw.fst.comp PolyRaw.fst).comp hc (α := A)
  apply Fast.and (linkedFast hE hu (hv.comp PolyRaw.fst))
  apply Fast.or
  · apply fastAll hC
    exact (fastEq (PolyRaw.fst.comp hu) (PolyRaw.snd.comp PolyRaw.fst)).not
  · apply fastAll hC
    have hq : PolyRaw (fun p : A × (ℕ × ℕ) => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
    have hU := PolyRaw.fst.comp hu (α := A × (ℕ × ℕ))
    have hV := PolyRaw.fst.comp hv (α := A × (ℕ × ℕ))
    exact ((fastEq hU hq).or ((fastEq hq (hV.comp PolyRaw.fst)).not.and
      (linkedFast (PolyRaw.fst.comp hE) hU hq))).imp
      (fastLt (PolyRaw.snd.comp PolyRaw.snd) (hV.comp PolyRaw.snd))

private theorem canonRows : PolyCanonical Rows :=
  polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)

private theorem decRows : PolyDecodable Rows :=
  polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)

private theorem canonInstance : PolyCanonical PowerDominatingSetInstance :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod canonRows polyCanonical_nat)

private theorem decInstance : PolyDecodable PowerDominatingSetInstance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod decRows polyDecodable_nat)

private theorem polyVerify : IsPolyTime verify := by
  have hc := PolyRaw.decodeElim (polyCanonical_prod canonInstance canonRows)
    (polyDecodable_prod decInstance decRows) polyCheck false
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (hp.comp hc) ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem linked_iff {i : PowerDominatingSetInstance} (hi : WellFormed i)
    {u v : Fin i.1} : Linked i.2.1 u.val v.val ↔ (Graph i).Adj u v := by
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rintro rfl
  exact (hi.1.2 _ (h.elim id id)).2.2.1 rfl

private theorem linked_bounds {i : PowerDominatingSetInstance} (hi : WellFormed i)
    {u v : ℕ} (h : Linked i.2.1 u v) : u < i.1 ∧ v < i.1 := by
  rcases h with h | h
  · exact ⟨(hi.1.2 _ h).1, (hi.1.2 _ h).2.1⟩
  · exact ⟨(hi.1.2 _ h).2.1, (hi.1.2 _ h).1⟩

private theorem mem_ends {E : Rows} {u v : ℕ} (h : Linked E u v) : u ∈ ends E := by
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_map_of_mem h)
  · exact List.mem_append_right _ (List.mem_map_of_mem h)

private theorem sound {i : PowerDominatingSetInstance} {c : Rows} (hc : Valid i c) :
    PowerDominatingSetFeasible i := by
  obtain ⟨hi, hk, hd, hstep⟩ := hc
  let T := Finset.univ.filter fun v : Fin i.1 => v.val ∈ c.map Prod.fst
  have mem (v : Fin i.1) : v ∈ T ↔ ∃ p ∈ c, p.1 = v.val := by simp [T]
  refine ⟨Tᶜ, ?_, ?_⟩
  · have eq : T.image Fin.val = (c.map Prod.fst).toFinset := by
      ext a
      simp only [Finset.mem_image, mem, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨v, h, rfl⟩; exact h
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨_, _, h, _⟩ := hstep p hp
        exact ⟨⟨p.1, (linked_bounds hi h).2⟩, ⟨p, hp, rfl⟩, rfl⟩
    have he := congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hd,
      List.length_map] at he
    rw [Finset.card_compl, Fintype.card_fin, he]
    omega
  · have obs (r : ℕ) (v : Fin i.1) (hr : ∀ p ∈ c, p.1 = v.val → p.2 < r) :
        Observed (Graph i) Tᶜ v := by
      induction r using Nat.strong_induction_on generalizing v with
      | ind r ih =>
        by_cases hv : v ∈ T
        · obtain ⟨p, hp, he⟩ := (mem v).mp hv
          obtain ⟨a, _, ha, h⟩ := hstep p hp
          rw [he] at ha h
          let u : Fin i.1 := ⟨a, (linked_bounds hi ha).1⟩
          have hu : (Graph i).Adj u v := (linked_iff hi).mp ha
          rcases h with h | h
          · apply Observed.adj _ hu
            rw [Finset.mem_compl, mem]
            rintro ⟨q, hq, heq⟩
            exact h _ hq heq.symm
          · refine Observed.propagate (ih p.2 (hr p hp he) u ?_) hu (fun w hw hne =>
              ih p.2 (hr p hp he) w ?_)
            · exact fun q hq e => h q hq (Or.inl e.symm)
            · intro q hq e
              apply h q hq
              rw [e]
              exact Or.inr ⟨Fin.val_ne_of_ne hne, (linked_iff hi).mpr hw⟩
        · exact .mem (Finset.mem_compl.mpr hv)
    exact fun v => obs (c.toFinset.sup Prod.snd + 1) v fun p hp _ =>
      Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) (List.mem_toFinset.mpr hp))

-- In a nonempty set of unranked vertices, take a first applicable observation.
private theorem firstStep {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (ht : T ⊆ Sᶜ) {v : Fin n} (hv : Observed G S v) (hm : v ∈ T) :
    ∃ p ∈ T, ∃ u, G.Adj u p ∧ (u ∈ S ∨ (u ∉ T ∧ ∀ w, G.Adj u w → w ≠ p → w ∉ T)) := by
  classical
  induction hv with
  | mem h => exact (Finset.mem_compl.mp (ht hm) h).elim
  | adj h ha => exact ⟨_, hm, _, ha, Or.inl h⟩
  | @propagate u p _ ha _ ih ih' =>
    by_cases hu : u ∈ T
    · exact ih hu
    by_cases h : ∀ w, G.Adj u w → w ≠ p → w ∉ T
    · exact ⟨p, hm, u, ha, Or.inr ⟨hu, h⟩⟩
    push Not at h
    obtain ⟨w, hw, hne, hmem⟩ := h
    exact ih' w hw hne hmem

private theorem ranks {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : ∀ v, Observed G S v) (T : Finset (Fin n)) (ht : T ⊆ Sᶜ)
    (a : ℕ) (ha : a + T.card ≤ n) :
    ∃ r : Fin n → ℕ, ∀ v ∈ T, a ≤ r v ∧ r v < n ∧ ∃ u, G.Adj u v ∧
      (u ∈ S ∨ ∀ w ∈ T, (u = w ∨ (w ≠ v ∧ G.Adj u w)) → r w < r v) := by
  classical
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨p, hp, u, hu, hs⟩ := firstStep ht (h x) hx
    have hcard := Finset.card_erase_add_one hp
    obtain ⟨r, hr⟩ := ih _ (Finset.erase_ssubset hp) ((Finset.erase_subset _ _).trans ht)
      (a + 1) (by omega)
    refine ⟨Function.update r p a, fun v hv => ?_⟩
    by_cases he : v = p
    · subst v
      rw [Function.update_self]
      refine ⟨le_rfl, by omega, u, hu, hs.imp_right ?_⟩
      rintro ⟨h₁, h₂⟩ w hw (rfl | ⟨hne, he⟩)
      · exact (h₁ hw).elim
      · exact (h₂ w he hne hw).elim
    · rw [Function.update_of_ne he]
      obtain ⟨hl, hb, t, ht', hs'⟩ := hr v (Finset.mem_erase.mpr ⟨he, hv⟩)
      refine ⟨by omega, hb, t, ht', hs'.imp_right ?_⟩
      intro h' w hw hw'
      by_cases e : w = p
      · rw [e, Function.update_self]; exact hl
      rw [Function.update_of_ne e]
      exact h' w (Finset.mem_erase.mpr ⟨e, hw⟩) hw'

private theorem complete {x : Bits} {i : PowerDominatingSetInstance}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hf : PowerDominatingSetFeasible i) :
    ∃ c : Rows, (bitEncode c).length ≤ 2 * x.length * (6 * x.length + 3) ∧ Valid i c := by
  obtain ⟨S, hk, h⟩ := hf
  have hcard : Sᶜ.card = i.1 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨r, hr⟩ := ranks h Sᶜ (Finset.Subset.refl _) 0 (by omega)
  let c := Sᶜ.toList.map fun v => (v.val, r v)
  have mem (p : ℕ × ℕ) : p ∈ c ↔ ∃ v ∈ Sᶜ, (v.val, r v) = p := by simp [c]
  have len : c.length = Sᶜ.card := by simp [c]
  have step (v : Fin i.1) (hv : v ∈ Sᶜ) := (hr v hv).2.2
  refine ⟨c, ?_, hi, by omega, ?_, ?_⟩
  · have sub : Sᶜ.image Fin.val ⊆ (ends i.2.1).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u, hu, _⟩ := step v hv
      exact List.mem_toFinset.mpr (mem_ends ((linked_iff hi).mpr hu.symm))
    have hlen := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hlen
    simp only [ends, List.length_append, List.length_map] at hlen
    have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn : i.1.size ≤ x.length := by
      obtain ⟨b, d, heq, hb, _⟩ := decoded_pair_parts hx
      have hbn : decodeNat b = i.1 := Option.some.inj hb
      rw [heq, List.length_append, length_delimit, ← hbn]
      have := MinimumEquivalentDigraph.size_decodeNat_le b
      omega
    refine (MinimumEquivalentDigraph.length_encode_list_le c (3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul (by omega) (by omega))
    intro p hp
    obtain ⟨v, hv, rfl⟩ := (mem p).mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have hv' := (Nat.size_le_size v.isLt.le).trans hn
    have hr' := (Nat.size_le_size (hr v hv).2.1.le).trans hn
    dsimp only
    omega
  · rw [show c.map Prod.fst = Sᶜ.toList.map Fin.val by simp [c, Function.comp_def]]
    exact (Finset.nodup_toList _).map Fin.val_injective
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := (mem p).mp hp
    obtain ⟨u, hu, hs⟩ := step v hv
    have he := (linked_iff hi).mpr hu
    refine ⟨u.val, mem_ends he, he, ?_⟩
    rcases hs with hs | hs
    · left
      intro q hq
      obtain ⟨w, hw, rfl⟩ := (mem q).mp hq
      exact fun e => Finset.mem_compl.mp hw (Fin.ext e ▸ hs)
    · right
      intro q hq
      obtain ⟨w, hw, rfl⟩ := (mem q).mp hq
      exact fun h' => hs w hw (h'.imp Fin.ext fun h'' =>
        ⟨fun e => h''.1 (congrArg Fin.val e), (linked_iff hi).mp h''.2⟩)

private theorem verify_eq (x w : Bits) : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  unfold verify
  rw [ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := PowerDominatingSetInstance) x <;>
    cases hw : bitDecode (α := Rows) w <;> simp [hx, hw, check_iff]

private theorem membership : powerDominatingSetDec ∈ NP := by
  refine ⟨2 * Polynomial.X * (6 * Polynomial.X + 3), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PowerDominatingSetInstance) x with
  | none => simp [powerDominatingSetDec, hx, verify_eq]
  | some i =>
    simp only [powerDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hc, hv⟩ := complete hx hi hf
      exact ⟨bitEncode c, by simpa using hc, (verify_eq ..).mpr
        ⟨i, c, hx, bitDecode_bitEncode _, hv⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨j, c, hj, _, hv⟩ := (verify_eq ..).mp h
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact ⟨hv.1, sound hv⟩

/-! ### True twins on the incidence graph -/

private def block (e : ℕ × ℕ) : Rows :=
  let a := e.1 + e.1
  let b := e.2 + e.2
  [(a, b), (a, b + 1), (a + 1, b), (a + 1, b + 1)]

-- The incidence construction always has n ≤ |E| + 1. The cutoff keeps the map polynomial
-- on arbitrary binary inputs, where enumerating all n vertices could be exponential.
private def double (i : PowerDominatingSetInstance) : PowerDominatingSetInstance :=
  let m := min i.1 (i.2.1.length + 1)
  (i.1 + i.1, ((List.range m).map fun a => (a + a, a + a + 1)) ++ i.2.1.flatMap block, i.2.2)

private theorem mem_block (a b : ℕ) (e : ℕ × ℕ) :
    (a, b) ∈ block e ↔ (a / 2, b / 2) = e := by
  rcases e with ⟨x, y⟩
  simp only [block, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

private theorem mem_cross (a b : ℕ) (E : Rows) :
    (a, b) ∈ E.flatMap block ↔ (a / 2, b / 2) ∈ E := by
  simp [List.mem_flatMap, mem_block]

private theorem mem_double {i : PowerDominatingSetInstance} (hn : i.1 ≤ i.2.1.length + 1)
    (a b : ℕ) : (a, b) ∈ (double i).2.1 ↔
      (a / 2 = b / 2 ∧ a < b ∧ b / 2 < i.1) ∨ (a / 2, b / 2) ∈ i.2.1 := by
  simp only [double, min_eq_left hn, List.mem_append, mem_cross, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  apply or_congr_left
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; omega
  · intro h; exact ⟨b / 2, h.2.2, by omega, by omega⟩

private theorem double_formed {i : PowerDominatingSetInstance} (hi : WellFormed i)
    (hn : i.1 ≤ i.2.1.length + 1) : WellFormed (double i) := by
  refine ⟨⟨?_, ?_⟩, hi.2⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_range.map ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      have := (Prod.mk.inj h).1
      omega
    · intro e _; simp [block]
    · apply hi.1.1.imp
      intro e f h
      apply List.disjoint_left.mpr
      rintro ⟨a, b⟩ ha hb
      exact h (((mem_block a b e).mp ha).symm.trans ((mem_block a b f).mp hb))
    · rintro p hp _ hq rfl
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      have := (hi.1.2 _ ((mem_cross _ _ _).mp hq)).2.2.1
      dsimp only at this
      omega
  · rintro ⟨a, b⟩ hab
    rw [mem_double hn] at hab
    change a < i.1 + i.1 ∧ b < i.1 + i.1 ∧ a ≠ b ∧ (b, a) ∉ (double i).2.1
    rw [mem_double hn]
    rcases hab with h | h
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h' | h')
      · omega
      · exact (hi.1.2 _ h').2.2.1 h.1.symm
    · obtain ⟨ha, hb, ne, rev⟩ := hi.1.2 _ h
      dsimp only at ha hb ne rev
      exact ⟨by omega, by omega, by omega, not_or.mpr ⟨fun h' => ne h'.1.symm, rev⟩⟩

private def project {n : ℕ} (v : Fin (n + n)) : Fin n := ⟨v.val / 2, by omega⟩

private def leftCopy {n : ℕ} (v : Fin n) : Fin (n + n) := ⟨v.val + v.val, by omega⟩

private theorem project_left {n : ℕ} (v : Fin n) : project (leftCopy v) = v := by
  ext; simp only [project, leftCopy]; omega

private theorem otherCopy {n : ℕ} (v : Fin (n + n)) :
    ∃ w : Fin (n + n), project w = project v ∧ w ≠ v := by
  let a := project v
  let b : Fin (n + n) := ⟨a.val + a.val + 1, by omega⟩
  by_cases he : leftCopy a = v
  · refine ⟨b, ?_, ?_⟩
    · change project b = a
      ext; simp only [project, b]; omega
    · rw [← he]; simp [b, leftCopy, Fin.ext_iff]
  exact ⟨leftCopy a, project_left a, he⟩

private theorem double_adj {i : PowerDominatingSetInstance} (hn : i.1 ≤ i.2.1.length + 1)
    {a b : Fin (i.1 + i.1)} (hne : a ≠ b) : (Graph (double i)).Adj a b ↔
      project a = project b ∨ (DominatingSet.Graph i).Adj (project a) (project b) := by
  change (a ≠ b ∧ ((a.val, b.val) ∈ (double i).2.1 ∨ (b.val, a.val) ∈ (double i).2.1)) ↔
    project a = project b ∨ (project a ≠ project b ∧
      ((a.val / 2, b.val / 2) ∈ i.2.1 ∨ (b.val / 2, a.val / 2) ∈ i.2.1))
  rw [and_iff_right hne, mem_double hn, mem_double hn]
  by_cases h : project a = project b
  · rw [or_iff_left_of_imp (fun _ => h)]
    have he : a.val / 2 = b.val / 2 := congrArg Fin.val h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | gt
    · exact iff_of_true (Or.inl (Or.inl ⟨he, lt, (project b).isLt⟩)) h
    · exact iff_of_true (Or.inr (Or.inl ⟨he.symm, gt, (project a).isLt⟩)) h
  · have he : a.val / 2 ≠ b.val / 2 := fun e => h (Fin.ext e)
    simp only [he, Ne.symm he, h, false_and, false_or, ne_eq, not_false_eq_true, true_and]

private theorem double_feasible {i : PowerDominatingSetInstance} (hn : i.1 ≤ i.2.1.length + 1) :
    PowerDominatingSetFeasible (double i) ↔ DominatingSet.DominatingSetFeasible i := by
  constructor
  · rintro ⟨S, hs, ho⟩
    let D : Finset (Fin i.1) := S.image project
    refine ⟨D, Finset.card_image_le.trans hs, ?_⟩
    let P (v : Fin i.1) := v ∈ D ∨ ∃ u ∈ D, (DominatingSet.Graph i).Adj u v
    have holds (v : Fin (i.1 + i.1)) (hv : Observed (Graph (double i)) S v) : P (project v) := by
      induction hv with
      | mem h => exact Or.inl (Finset.mem_image_of_mem project h)
      | @adj u v h ha =>
        have hu : project u ∈ D := Finset.mem_image_of_mem project h
        rcases (double_adj hn ha.ne).mp ha with e | h'
        · exact Or.inl (e ▸ hu)
        · exact Or.inr ⟨_, hu, h'⟩
      | @propagate u v _ ha _ ih ih' =>
        rcases (double_adj hn ha.ne).mp ha with e | h'
        · rw [← e]; exact ih
        -- For propagation from a different pair, the other twin was observed already.
        obtain ⟨w, hw, hne⟩ := otherCopy v
        have huw : u ≠ w := fun e => h'.ne ((congrArg project e).trans hw)
        rw [← hw]
        exact ih' w ((double_adj hn huw).mpr (Or.inr (hw.symm ▸ h'))) hne
    intro v
    exact project_left v ▸ holds (leftCopy v) (ho _)
  · rintro ⟨D, hd, h⟩
    refine ⟨D.image leftCopy, Finset.card_image_le.trans hd, fun v => ?_⟩
    obtain ⟨u, hu, he⟩ : ∃ u ∈ D, u = project v ∨ (DominatingSet.Graph i).Adj u (project v) := by
      rcases h (project v) with hm | ⟨u, hu, ha⟩
      · exact ⟨_, hm, Or.inl rfl⟩
      · exact ⟨u, hu, Or.inr ha⟩
    have hs := Finset.mem_image_of_mem leftCopy hu
    by_cases e : leftCopy u = v
    · exact .mem (e ▸ hs)
    exact .adj hs ((double_adj hn e).mpr (by rw [project_left]; exact he))

private theorem rawBlock : PolyRaw block := by
  have ha : PolyRaw (fun p : ℕ × ℕ => p.1 + p.1) := rawAdd PolyRaw.fst PolyRaw.fst
  have hb : PolyRaw (fun p : ℕ × ℕ => p.2 + p.2) := rawAdd PolyRaw.snd PolyRaw.snd
  have ha' := ha.comp PolyRaw.succ
  have hb' := hb.comp PolyRaw.succ
  exact (ha.pair hb).cons ((ha.pair hb').cons ((ha'.pair hb).cons (ha'.pair hb').singleton))

private theorem rawDouble : PolyRaw double := by
  have hn : PolyRaw (fun i : PowerDominatingSetInstance => i.1) := PolyRaw.fst
  have he : PolyRaw (fun i : PowerDominatingSetInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hl := (he.comp PolyRaw.length).comp PolyRaw.succ
  have hm : PolyRaw (fun i : PowerDominatingSetInstance => min i.1 (i.2.1.length + 1)) := by
    refine (PolyRaw.ite ((hn.pair hl).comp PolyRaw.natLt) hn hl).congr fun i => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  have hr := hm.range (Polynomial.X + 1) (by
    intro i
    have := decoded_middle_list_length_le (bitDecode_bitEncode i)
    simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] using
      (min_le_right i.1 (i.2.1.length + 1)).trans (Nat.add_le_add_right this 1))
  have ha : PolyRaw (fun p : PowerDominatingSetInstance × ℕ => p.2 + p.2) :=
    rawAdd PolyRaw.snd PolyRaw.snd
  have ht := PolyRaw.listMap (f := fun _ (a : ℕ) => (a + a, a + a + 1)) hr
    (ha.pair (ha.comp PolyRaw.succ))
  have hx := PolyRaw.listFlatMap (f := fun _ => block) he (PolyRaw.snd.comp rawBlock)
  exact (rawAdd hn hn).pair ((ht.append hx).pair (PolyRaw.snd.comp PolyRaw.snd))

private def convert (x : Bits) : Bits :=
  (bitDecode (α := PowerDominatingSetInstance) x).elim [] fun i =>
    if simple i then bitEncode (double i) else []

private theorem polyConvert : IsPolyTime convert := by
  have henc : PolyRaw (bitEncode (α := PowerDominatingSetInstance)) :=
    ⟨bitEncode, polyEncode, fun _ => rfl⟩
  exact PolyRaw.decodeElim canonInstance decInstance
    (PolyRaw.ite (simpleFast.test simple_iff) (rawDouble.comp henc) PolyRaw.nil) []

private theorem convert_correct {i : PowerDominatingSetInstance} (hn : i.1 ≤ i.2.1.length + 1)
    (hk : 0 < i.2.2) : DominatingSet.dominatingSetDec (bitEncode i) =
      powerDominatingSetDec (convert (bitEncode i)) := by
  have hw : WellFormed i ↔ DominatingSet.WellFormed i := and_iff_left hk
  rw [Bool.eq_iff_iff]
  by_cases h : WellFormed i
  · simp only [convert, bitDecode_bitEncode, Option.elim_some, (simple_iff i).mpr h, ↓reduceIte,
      DominatingSet.dominatingSetDec, powerDominatingSetDec, decide_eq_true_eq,
      double_formed h hn, hw.mp h, true_and, double_feasible hn]
  · have hs : simple i ≠ true := mt (simple_iff i).mp h
    have hno : powerDominatingSetDec [] = false := rfl
    simp only [convert, bitDecode_bitEncode, Option.elim_some, hs, ↓reduceIte, hno,
      DominatingSet.dominatingSetDec, decide_eq_true_eq, ← hw, h, false_and, Bool.false_eq_true]

private theorem links_length (E : Rows) (a : ℕ) :
    E.length ≤ (DominatingSet.incidenceLinks a E).length := by
  induction E generalizing a with
  | nil => simp
  | cons _ E ih =>
    simp only [DominatingSet.incidenceLinks, List.length_cons]
    have := ih (a + 1)
    omega

private theorem hardness :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec powerDominatingSetDec := by
  refine ⟨convert ∘ DominatingSet.coverToDomination, DominatingSet.polyCover.comp polyConvert,
    fun x => (DominatingSet.coverToDomination_correct x).trans ?_⟩
  simp only [Function.comp_apply, DominatingSet.coverToDomination]
  split
  · rename_i k n bits _
    split
    · apply convert_correct
      · simp only [DominatingSet.incidenceInstance, List.length_append, List.length_map,
          List.length_range]
        have := links_length (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits
          n bits) (n + 2)
        omega
      · exact Nat.succ_pos _
    · rfl
  · rfl

/-- **POWER DOMINATING SET is NP-complete.** Source: Haynes, Hedetniemi, Hedetniemi, and
Henning (2002). -/
public theorem powerDominatingSet_npComplete :
    powerDominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L powerDominatingSetDec :=
  ⟨membership, fun L hL => (vertexCoverDec_npHard L hL).trans hardness⟩

end MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet
