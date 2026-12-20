/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort

/-!
# Three-dimensional stable matching belongs to NP

Two arrays give the second and third partners of each first agent. To bound the loops even
on malformed inputs, the certificate also supplies the lists of agent indices and rank indices.
Checking consecutive entries and the length verifies each index list. Instead of multiplying
binary numbers to check the size of a ranking, we check that each pair occurs exactly once.

The polynomial-time checks below work on arbitrary decodable payloads, not just canonical
encodings. Each bounded quantifier runs a frame loop with the preceding variables as context.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Row := List (ℕ × ℕ)
private abbrev Instance := ThreeDimensionalStableMatchingInstance

/-! ### Reading data and checking predicates on decoded payloads -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Checks (P : α → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s x, bitDecode s = some x → (t s = true ↔ P x)

private theorem readSelf : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun s x hs => (decode_pair_fields (h s x hs)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun s x hs => (decode_pair_fields (h s x hs)).2⟩

private theorem Reads.lift {f : α → β} (hf : Reads f) : Reads fun x : α × γ => f x.1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ hs => h _ _ (decode_pair_fields hs).1⟩

private theorem Reads.get {f : α → List β} {j : α → ℕ} (hf : Reads f) (hj : Reads j) (d : β) :
    Reads fun x => (f x).getD (j x) d := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, hk'⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hr) (polyFrameAt hk hr) (polyConst (bitEncode d)), ?_⟩
  intro s x hs
  have hx := h s x hs
  have he : decodeNat (k s) = j x := Option.some.inj (hk' s x hs)
  dsimp only
  rw [frameLt_decode hx, ← he]
  by_cases hl : decodeNat (k s) < (f x).length
  · rw [ite_eq_left (decide_eq_true hl), List.getD_eq_getElem _ _ hl]
    exact frameAt_decode hx hl
  · simp [hl, List.getD_eq_getElem?_getD]

private theorem Checks.and {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun x => P x ∧ Q x := by
  obtain ⟨p, h₁, h₂⟩ := hp
  obtain ⟨q, h₃, h₄⟩ := hq
  exact ⟨_, combine Bool.and h₁ h₃, fun s x h => by rw [Bool.and_eq_true, h₂ s x h, h₄ s x h]⟩

private theorem Checks.not {P : α → Prop} (hp : Checks P) : Checks fun x => ¬ P x := by
  obtain ⟨p, h₁, h₂⟩ := hp
  exact ⟨_, polyNotB h₁, fun s x h => by simp [← h₂ s x h]⟩

private theorem Checks.imp {P Q : α → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks fun x => P x → Q x := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

private theorem decodePack {s b : Bits} {x : α} {a : β} (hs : bitDecode s = some x)
    (hb : bitDecode b = some a) : bitDecode (delimit s ++ b) = some (x, a) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hs, hb]

private theorem Checks.all {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun x => ∀ a ∈ f x, P x a := by
  classical
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨p, h₁, h₂⟩ := hp
  let t : Bits → Bits → Bool := fun s b => p (delimit s ++ b)
  have ht : IsPolyTime fun s => t (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp h₁
  refine ⟨_, polyAllF ht (c := fun s => s) ⟨Turing.idComputableInPolyTime bitEncode⟩ hr,
    fun s x hs => ?_⟩
  have he (b : Bits) (a : β) (hb : bitDecode b = some a) : t s b = decide (P x a) := by
    exact Bool.eq_iff_iff.mpr ((h₂ _ _ (decodePack hs hb)).trans (decide_eq_true_iff).symm)
  rw [allF_decode (h s x hs) (Q := fun a => decide (P x a)) he]
  simp

private theorem Checks.ex {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Checks fun z : α × β => P z.1 z.2) : Checks fun x => ∃ a ∈ f x, P x a := by
  simpa only [not_forall, exists_prop, not_not] using (Checks.all (P := fun x a => ¬ P x a)
    hf hp.not).not

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x < g x := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, hk'⟩ := hg
  exact ⟨_, polyNatLt hr hk, fun s x hs => by
    rw [decide_eq_true_eq, Option.some.inj (h s x hs), Option.some.inj (hk' s x hs)]⟩

private theorem Reads.eqNat {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => f x = g x := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, hk'⟩ := hg
  exact ⟨_, polyNatEq hr hk, fun s x hs => by
    rw [decide_eq_true_eq, Option.some.inj (h s x hs), Option.some.inj (hk' s x hs)]⟩

private theorem Reads.len {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun x => (f x).length = g x := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, hk'⟩ := hg
  exact ⟨_, polyFrameCountEq hk hr, fun s x hs => by
    rw [frameCountEq_decode (h s x hs), decide_eq_true_eq, Option.some.inj (hk' s x hs)]⟩

end

/-! ### Index lists -/

-- Shifting the list one place and appending the bound lets a lockstep loop check every
-- adjacent comparison, including the last one with the bound.
private theorem shift_decode {s b : Bits} {l : List ℕ} {n : ℕ}
    (h : bitDecode s = some l) (hb : bitDecode b = some n) :
    bitDecode (afterFrame (s ++ delimit b)) = some (l ++ [n]).tail := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hps]
  cases ps with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst l
    have he : afterFrame (delimit b) = [] := by simpa using afterFrame_delimit b []
    simp only [List.map_nil, List.flatten_nil, List.nil_append, he, List.tail_cons]
    rfl
  | cons p ps =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases ht : ps.mapM (bitDecode (α := ℕ)) with
    | none => simp [ht, show bitDecode (α := ℕ) p = some (decodeNat p) from rfl] at hm
    | some t =>
      have he : decodeNat p :: t = l := by
        simpa [ht, show bitDecode (α := ℕ) p = some (decodeNat p) from rfl] using hm
      subst l
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
        List.cons_append, List.tail_cons]
      rw [show (ps.map delimit).flatten ++ delimit b = ((ps ++ [b]).map delimit).flatten by simp]
      change (undelimitBlocks _).bind (List.mapM bitDecode) = some (t ++ [n])
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      simp [List.mapM_append, ht, hb]

private theorem adjacent_iff (l : List ℕ) (n : ℕ) :
    ((l.zip (l ++ [n]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (l ++ [n]).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change (decide (x < y) && ((y :: ys).zip ((y :: ys) ++ [n]).tail).all
        (fun p => decide (p.1 < p.2))) = true ↔ (x :: y :: (ys ++ [n])).Pairwise (· < ·)
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons]
      constructor
      · rintro ⟨hxy, h⟩
        refine ⟨fun z hz => ?_, h⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hxy.trans ((List.pairwise_cons.mp h).1 z hz)
      · exact fun h => ⟨h.1 y List.mem_cons_self, h.2⟩

private theorem range_iff (l : List ℕ) (n : ℕ) :
    l = List.range n ↔ l.length = n ∧ (l ++ [n]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  constructor
  · rintro rfl
    exact ⟨List.length_range, List.pairwise_lt_range, by simp,
      fun a ha b hb => by simpa [List.mem_singleton.mp hb] using List.mem_range.mp ha⟩
  · rintro ⟨hl, hp, -, hb⟩
    have hs : l ⊆ List.range n := fun a ha => List.mem_range.mpr (hb a ha n (by simp))
    have hd : l.Nodup := hp.imp (fun h => ne_of_lt h)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim) hp
      List.pairwise_lt_range ((List.subperm_of_subset hd hs).perm_of_length_le (by simp [hl]))

private theorem Reads.range {α : Type} [BitstringEncoding α] {f : α → List ℕ} {g : α → ℕ}
    (hf : Reads f) (hg : Reads g) : Checks fun x => f x = List.range (g x) := by
  simp only [range_iff]
  refine (hf.len hg).and ?_
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, hk'⟩ := hg
  let p : Bits → Bits → Bits → Bool := fun _ a b => decide (decodeNat a < decodeNat b)
  have hp : IsPolyTime fun s => p (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, polyAll2 hp (polyConst []) hr
    ((polyAppend hr (hk.comp polyDelimit)).comp polyAfterFrame),
    fun s x hs => ?_⟩
  have hx := h s x hs
  have hy := shift_decode hx (hk' s x hs)
  dsimp only [Function.comp_apply]
  rw [all2_decode hx hy (Q := fun a b => decide (a < b)) (fun _ _ _ _ ha hb => by
    simp [p, Option.some.inj ha, Option.some.inj hb])]
  rw [Bool.and_eq_true, decide_eq_true_eq, adjacent_iff]
  simp

/-! ### Rankings and strict comparisons -/

private def rowOk (n m : ℕ) (u v : List ℕ) (r : Row) : Prop :=
  r.length = m ∧ (∀ p ∈ r, p.1 < n ∧ p.2 < n) ∧
    (∀ a ∈ u, ∀ b ∈ u, ∃ p ∈ r, p.1 = a ∧ p.2 = b) ∧
    ∀ j ∈ v, ∀ k ∈ v, r.getD j (0, 0) = r.getD k (0, 0) → j = k

private theorem rowOk_iff {n m : ℕ} {r : Row} :
    rowOk n m (List.range n) (List.range m) r ↔ r.length = m ∧ IsRanking n r := by
  simp only [rowOk, List.mem_range, IsRanking]
  constructor
  · rintro ⟨hl, hb, hc, hu⟩
    have hd : r.Nodup := by
      refine List.nodup_iff_injective_getElem.mpr fun j k hjk => Fin.ext ?_
      apply hu j (hl ▸ j.isLt) k (hl ▸ k.isLt)
      rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
      exact hjk
    refine ⟨hl, (List.perm_ext_iff_of_nodup hd (List.nodup_range.product List.nodup_range)).mpr ?_⟩
    rintro ⟨a, b⟩
    rw [List.mem_product, List.mem_range, List.mem_range]
    refine ⟨hb _, fun h => ?_⟩
    obtain ⟨⟨x, y⟩, hp, rfl, rfl⟩ := hc a h.1 b h.2
    exact hp
  · rintro ⟨rfl, hp⟩
    have hd := hp.nodup_iff.mpr (List.nodup_range.product List.nodup_range)
    refine ⟨rfl, fun p h => ?_, fun a ha b hb => ?_, fun j hj k hk => ?_⟩
    · obtain ⟨h₁, h₂⟩ := List.mem_product.mp (hp.mem_iff.mp h)
      exact ⟨List.mem_range.mp h₁, List.mem_range.mp h₂⟩
    · exact ⟨(a, b), hp.mem_iff.mpr (List.mem_product.mpr
        ⟨List.mem_range.mpr ha, List.mem_range.mpr hb⟩), rfl, rfl⟩
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      exact hd.getElem_inj_iff.mp

-- Search for the two positions rather than computing the index of a pair.
private def earlier (v : List ℕ) (r : Row) (a b c d : ℕ) : Prop :=
  ∃ j ∈ v, ∃ k ∈ v, j < k ∧ r.getD j (0, 0) = (a, b) ∧ r.getD k (0, 0) = (c, d)

private theorem earlier_iff {n m : ℕ} {r : Row} (hr : r.length = m ∧ IsRanking n r)
    (a b c d : Fin n) : earlier (List.range m) r a b c d ↔ Prefers r (a, b) (c, d) := by
  obtain ⟨rfl, hp⟩ := hr
  unfold IsRanking at hp
  have hd := hp.nodup_iff.mpr (List.nodup_range.product List.nodup_range)
  have pos (x y : Fin n) : r.idxOf (x.val, y.val) < r.length :=
    List.idxOf_lt_length_iff.mpr (hp.mem_iff.mpr (List.mem_product.mpr
      ⟨List.mem_range.mpr x.isLt, List.mem_range.mpr y.isLt⟩))
  simp only [earlier, List.mem_range, Prefers]
  constructor
  · rintro ⟨j, hj, k, hk, hjk, he, hf⟩
    rw [List.getD_eq_getElem _ _ hj] at he
    rw [List.getD_eq_getElem _ _ hk] at hf
    rw [← he, ← hf, hd.idxOf_getElem j hj, hd.idxOf_getElem k hk]
    exact hjk
  · intro h
    refine ⟨_, pos a b, _, pos c d, h, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (pos a b), List.getElem_idxOf]
    · rw [List.getD_eq_getElem _ _ (pos c d), List.getElem_idxOf]

section

variable {α : Type} [BitstringEncoding α]

private theorem checksRow {n m : α → ℕ} {u v : α → List ℕ} {r : α → Row}
    (hn : Reads n) (hm : Reads m) (hu : Reads u) (hv : Reads v) (hr : Reads r) :
    Checks fun x => rowOk (n x) (m x) (u x) (v x) (r x) := by
  unfold rowOk
  refine (hr.len hm).and (Checks.and (Checks.all hr ?_) (Checks.and ?_ ?_))
  · exact ((readSelf.snd.fst).lt hn.lift).and (readSelf.snd.snd.lt hn.lift)
  · refine Checks.all hu (Checks.all hu.lift (Checks.ex hr.lift.lift ?_))
    exact (readSelf.snd.fst.eqNat readSelf.fst.fst.snd).and
      (readSelf.snd.snd.eqNat readSelf.fst.snd)
  · refine Checks.all hv (Checks.all hv.lift (Checks.imp ?_ (readSelf.fst.snd.eqNat readSelf.snd)))
    simp only [Prod.ext_iff]
    exact (((hr.lift.lift.get readSelf.fst.snd (0, 0)).fst).eqNat
      (hr.lift.lift.get readSelf.snd (0, 0)).fst).and
      ((hr.lift.lift.get readSelf.fst.snd (0, 0)).snd.eqNat
        (hr.lift.lift.get readSelf.snd (0, 0)).snd)

private theorem checksEarlier {v : α → List ℕ} {r : α → Row} {a b c d : α → ℕ}
    (hv : Reads v) (hr : Reads r) (ha : Reads a) (hb : Reads b) (hc : Reads c) (hd : Reads d) :
    Checks fun x => earlier (v x) (r x) (a x) (b x) (c x) (d x) := by
  unfold earlier
  refine Checks.ex hv (Checks.ex hv.lift (Checks.and (readSelf.fst.snd.lt readSelf.snd) ?_))
  simp only [Prod.ext_iff]
  have hj := (hr.lift (γ := ℕ)).lift (γ := ℕ) |>.get readSelf.fst.snd (0, 0)
  have hk := (hr.lift (γ := ℕ)).lift (γ := ℕ) |>.get readSelf.snd (0, 0)
  exact ((hj.fst.eqNat ha.lift.lift).and (hj.snd.eqNat hb.lift.lift)).and
    ((hk.fst.eqNat hc.lift.lift).and (hk.snd.eqNat hd.lift.lift))

end

/-! ### Matching and stability -/

private def partnerOk (n : ℕ) (u f : List ℕ) : Prop :=
  f.length = n ∧ (∀ a ∈ u, f.getD a 0 < n) ∧
    ∀ a ∈ u, ∀ b ∈ u, f.getD a 0 = f.getD b 0 → a = b

private theorem partner_equiv {n : ℕ} {f : List ℕ} (h : partnerOk n (List.range n) f) :
    ∃ e : Fin n ≃ Fin n, ∀ a : Fin n, f.getD a 0 = e a := by
  simp only [partnerOk, List.mem_range] at h
  let g : Fin n → Fin n := fun a => ⟨f.getD a 0, h.2.1 _ a.isLt⟩
  have hi : Function.Injective g := fun a b he =>
    Fin.ext (h.2.2 a a.isLt b b.isLt (congrArg Fin.val he))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), fun _ => rfl⟩

private def partners {n : ℕ} (e : Fin n ≃ Fin n) : List ℕ := List.ofFn fun i => (e i).val

private theorem partners_get {n : ℕ} (e : Fin n ≃ Fin n) (a : Fin n) :
    (partners e).getD a 0 = e a := by
  simp [partners, List.getD_eq_getElem?_getD]

private theorem partners_ok {n : ℕ} (e : Fin n ≃ Fin n) :
    partnerOk n (List.range n) (partners e) := by
  simp only [partnerOk, List.mem_range]
  refine ⟨by simp [partners], fun a ha => ?_, fun a ha b hb he => ?_⟩
  · rw [partners_get e ⟨a, ha⟩]
    exact (e _).isLt
  · rw [partners_get e ⟨a, ha⟩, partners_get e ⟨b, hb⟩] at he
    exact congrArg Fin.val (e.injective (Fin.ext he))

-- Enumerating the families of the second and third agents avoids inverse lookups:
-- the candidate triple is (a, f[b], g[d]), not (a, b, d).
private def blocks (i : Instance) (v f g : List ℕ) (a b d : ℕ) : Prop :=
  earlier v (i.2.1.getD a []) (f.getD b 0) (g.getD d 0) (f.getD a 0) (g.getD a 0) ∧
  earlier v (i.2.2.1.getD (f.getD b 0) []) a (g.getD d 0) b (g.getD b 0) ∧
  earlier v (i.2.2.2.getD (g.getD d 0) []) a (f.getD b 0) d (f.getD d 0)

private def rowsOk (i : Instance) (m : ℕ) (u v : List ℕ) : Prop :=
  i.2.1.length = i.1 ∧ i.2.2.1.length = i.1 ∧ i.2.2.2.length = i.1 ∧
    (∀ r ∈ i.2.1, rowOk i.1 m u v r) ∧ (∀ r ∈ i.2.2.1, rowOk i.1 m u v r) ∧
    ∀ r ∈ i.2.2.2, rowOk i.1 m u v r

private theorem rowsOk_iff {i : Instance} {m : ℕ} :
    rowsOk i m (List.range i.1) (List.range m) ↔
      WellFormed i ∧ (i.1 ≠ 0 → m = i.1 * i.1) := by
  have hlen : ((List.range i.1).product (List.range i.1)).length = i.1 * i.1 :=
    (List.length_product (List.range i.1) (List.range i.1)).trans (by simp)
  simp only [rowsOk, rowOk_iff, WellFormed]
  constructor
  · rintro ⟨h₁, h₂, h₃, ha, hb, hd⟩
    refine ⟨⟨h₁, h₂, h₃, fun r h => (ha r h).2, fun r h => (hb r h).2,
      fun r h => (hd r h).2⟩, fun hn => ?_⟩
    have h0 : 0 < i.2.1.length := h₁.symm ▸ Nat.pos_of_ne_zero hn
    obtain ⟨hl, hp⟩ := ha _ (List.getElem_mem h0)
    unfold IsRanking at hp
    rw [← hl, hp.length_eq, hlen]
  · rintro ⟨⟨h₁, h₂, h₃, ha, hb, hd⟩, hm⟩
    have aux {rs : List Row} (hl : rs.length = i.1) (h : ∀ r ∈ rs, IsRanking i.1 r)
        (r : Row) (hr : r ∈ rs) : r.length = m ∧ IsRanking i.1 r := by
      have hn : i.1 ≠ 0 := by rw [← hl]; exact (List.length_pos_of_mem hr).ne'
      have hp := h r hr
      refine ⟨?_, hp⟩
      unfold IsRanking at hp
      rw [hp.length_eq, hlen, hm hn]
    exact ⟨h₁, h₂, h₃, aux h₁ ha, aux h₂ hb, aux h₃ hd⟩

private theorem blocks_iff {i : Instance} {m : ℕ} {f g : List ℕ}
    (hr : rowsOk i m (List.range i.1) (List.range m)) {μ ν : Fin i.1 ≃ Fin i.1}
    (hf : ∀ a : Fin i.1, f.getD a 0 = μ a) (hg : ∀ a : Fin i.1, g.getD a 0 = ν a)
    (a b d : Fin i.1) : blocks i (List.range m) f g a b d ↔
      IsUnstableTriple i μ ν a (μ b) (ν d) := by
  obtain ⟨h₁, h₂, h₃, ha, hb, hd⟩ := hr
  have aux {rs : List Row} (hl : rs.length = i.1)
      (h : ∀ r ∈ rs, rowOk i.1 m (List.range i.1) (List.range m) r) (j : Fin i.1) :
      (rs.getD j []).length = m ∧ IsRanking i.1 (rs.getD j []) := by
    have hj : j.val < rs.length := hl.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact rowOk_iff.mp (h _ (List.getElem_mem hj))
  simp only [blocks, hf, hg, IsUnstableTriple, Equiv.symm_apply_apply]
  rw [earlier_iff (aux h₁ ha a) (μ b) (ν d) (μ a) (ν a),
    earlier_iff (aux h₂ hb (μ b)) a (ν d) b (ν b), earlier_iff (aux h₃ hd (ν d)) a (μ b) d (μ d)]

private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def valid (i : Instance) (m : ℕ) (u v f g : List ℕ) : Prop :=
  u = List.range i.1 ∧ v = List.range m ∧ rowsOk i m u v ∧ partnerOk i.1 u f ∧
    partnerOk i.1 u g ∧ ∀ a ∈ u, ∀ b ∈ u, ∀ d ∈ u, ¬ blocks i v f g a b d

private def accepts (q : Instance × Certificate) : Prop :=
  valid q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

private theorem sound {i : Instance} {w : Certificate} (h : accepts (i, w)) :
    WellFormed i ∧ ThreeDimensionalStableMatchingFeasible i := by
  obtain ⟨m, u, v, f, g⟩ := w
  simp only [accepts, valid] at h
  obtain ⟨rfl, rfl, hr, hf, hg, hs⟩ := h
  obtain ⟨μ, hμ⟩ := partner_equiv hf
  obtain ⟨ν, hν⟩ := partner_equiv hg
  refine ⟨(rowsOk_iff.mp hr).1, μ, ν, fun a b d => ?_⟩
  obtain ⟨b, rfl⟩ := μ.surjective b
  obtain ⟨d, rfl⟩ := ν.surjective d
  exact fun ht => hs a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt)
    d (List.mem_range.mpr d.isLt) ((blocks_iff hr hμ hν a b d).mpr ht)

private def witness {n : ℕ} (μ ν : Fin n ≃ Fin n) : Certificate :=
  (n * n, List.range n, List.range (n * n), partners μ, partners ν)

private theorem complete {i : Instance} (hw : WellFormed i) {μ ν : Fin i.1 ≃ Fin i.1}
    (hs : ∀ a b d : Fin i.1, ¬ IsUnstableTriple i μ ν a b d) : accepts (i, witness μ ν) := by
  have hr : rowsOk i (i.1 * i.1) (List.range i.1) (List.range (i.1 * i.1)) :=
    rowsOk_iff.mpr ⟨hw, fun _ => rfl⟩
  refine ⟨rfl, rfl, hr, partners_ok μ, partners_ok ν, fun a ha b hb d hd ht => ?_⟩
  exact hs _ _ _ ((blocks_iff hr (partners_get μ) (partners_get ν) ⟨a, List.mem_range.mp ha⟩
    ⟨b, List.mem_range.mp hb⟩ ⟨d, List.mem_range.mp hd⟩).mp ht)

/-! ### The polynomial-time verifier -/

section

variable {α : Type} [BitstringEncoding α]

private theorem checksPartner {n : α → ℕ} {u f : α → List ℕ}
    (hn : Reads n) (hu : Reads u) (hf : Reads f) :
    Checks fun x => partnerOk (n x) (u x) (f x) := by
  unfold partnerOk
  refine (hf.len hn).and (Checks.and (Checks.all hu ?_) (Checks.all hu (Checks.all hu.lift ?_)))
  · exact (hf.lift.get readSelf.snd 0).lt hn.lift
  · exact ((hf.lift.lift.get readSelf.fst.snd 0).eqNat
      (hf.lift.lift.get readSelf.snd 0)).imp (readSelf.fst.snd.eqNat readSelf.snd)

private theorem checksBlocks {i : α → Instance} {v f g : α → List ℕ} {a b d : α → ℕ}
    (hi : Reads i) (hv : Reads v) (hf : Reads f) (hg : Reads g)
    (ha : Reads a) (hb : Reads b) (hd : Reads d) :
    Checks fun x => blocks (i x) (v x) (f x) (g x) (a x) (b x) (d x) := by
  have hfb := hf.get hb 0
  have hgd := hg.get hd 0
  exact (checksEarlier hv (hi.snd.fst.get ha []) hfb hgd (hf.get ha 0) (hg.get ha 0)).and
    ((checksEarlier hv (hi.snd.snd.fst.get hfb []) ha hgd hb (hg.get hb 0)).and
      (checksEarlier hv (hi.snd.snd.snd.get hgd []) ha hfb hd (hf.get hd 0)))

private theorem checksRows {i : α → Instance} {m : α → ℕ} {u v : α → List ℕ}
    (hi : Reads i) (hm : Reads m) (hu : Reads u) (hv : Reads v) :
    Checks fun x => rowsOk (i x) (m x) (u x) (v x) := by
  have hn := hi.fst
  have ha := hi.snd.fst
  have hb := hi.snd.snd.fst
  have hd := hi.snd.snd.snd
  have hr := checksRow (hn.lift (γ := Row)) hm.lift hu.lift hv.lift readSelf.snd
  exact (ha.len hn).and ((hb.len hn).and ((hd.len hn).and
    ((Checks.all ha hr).and ((Checks.all hb hr).and (Checks.all hd hr)))))

end

private theorem checksAccepts : Checks accepts := by
  have hi : Reads (fun q : Instance × Certificate => q.1) := readSelf.fst
  have hw : Reads (fun q : Instance × Certificate => q.2) := readSelf.snd
  have hm := hw.fst
  have hu := hw.snd.fst
  have hv := hw.snd.snd.fst
  have hf := hw.snd.snd.snd.fst
  have hg := hw.snd.snd.snd.snd
  unfold accepts valid
  refine (hu.range hi.fst).and ((hv.range hm).and ((checksRows hi hm hu hv).and
    ((checksPartner hi.fst hu hf).and ((checksPartner hi.fst hu hg).and ?_))))
  refine Checks.all hu (Checks.all hu.lift (Checks.all hu.lift.lift (Checks.not ?_)))
  exact checksBlocks hi.lift.lift.lift hv.lift.lift.lift hf.lift.lift.lift hg.lift.lift.lift
    readSelf.fst.fst.snd readSelf.fst.snd readSelf.snd

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Instance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some w => decide (accepts (i, w))
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hn (polyDecodable_prod ht (polyDecodable_prod ht ht))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl hl)))
  obtain ⟨p, hp, h⟩ := checksAccepts
  have test := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hp)
  refine polyFromRaw test ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]
  cases h₁ : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    cases h₂ : bitDecode (α := Certificate) w with
    | none => simp
    | some t =>
      apply Bool.eq_iff_iff.mpr
      simpa using h _ _ (decodePack h₁ h₂)

/-! ### Certificate size and membership -/

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (μ ν : Fin i.1 ≃ Fin i.1) :
    (bitEncode (witness μ ν)).length ≤
      2 * (x.length * x.length) + 4 + 5 * (x.length * (2 * x.length + 1)) +
        2 * (x.length * x.length * (2 * (x.length * x.length) + 1)) := by
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le hx
  have hm := Nat.mul_self_le_mul_self hn
  have hs : (i.1 * i.1).size ≤ x.length * x.length :=
    Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
  have rangeBound {m k : ℕ} (h : m ≤ k) := bounded_nat_list_encode_length_le (List.range m) k
    (by simpa using h) (fun _ ha => (List.mem_range.mp ha).trans_le h)
  have arrayBound (e : Fin i.1 ≃ Fin i.1) := bounded_nat_list_encode_length_le (partners e) x.length
    (by simpa [partners] using hn) (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [partners, List.getElem_ofFn]
      exact (e _).isLt.trans_le hn)
  have h₁ := rangeBound hn
  have h₂ := rangeBound hm
  have h₃ := arrayBound μ
  have h₄ := arrayBound ν
  change (delimit (bitEncode (i.1 * i.1)) ++ (delimit (bitEncode (List.range i.1)) ++
    (delimit (bitEncode (List.range (i.1 * i.1))) ++
      (delimit (bitEncode (partners μ)) ++ bitEncode (partners ν))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **THREE-DIMENSIONAL STABLE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalStableMatching_mem_NP :
    threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP := by
  let z : Polynomial ℕ := Polynomial.X
  let q := z * z
  refine ⟨2 * q + 4 + 5 * (z * (2 * z + 1)) + 2 * (q * (2 * q + 1)), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [threeDimensionalStableMatchingDec, hx, verify]
  | some i =>
    simp only [threeDimensionalStableMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, μ, ν, hs⟩
      refine ⟨bitEncode (witness μ ν), ?_, ?_⟩
      · simpa [q, z] using short hx hw μ ν
      · simp [verify, hx, complete hw hs]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hw] at hv
      | some t => exact sound (w := t) (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching
