/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Interval graph completion belongs to NP

The certificate gives a table `(vertex, left, right)` and a list of extra edges. The verifier
looks up extra edges only in increasing endpoint order. Comparing a row with itself enforces
nonempty intervals. Between distinct vertex keys the verifier checks that intersections match
the union of the input and extra edges. We use the input edge list itself as the identity
coloring to check graph syntax.

Only vertices incident to input edges need table entries: all other vertices can use distinct
negative points. To compress a real representation it suffices to count *left* endpoints at or
below each endpoint, since every comparison needed has a left endpoint on its left side.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification (gcCheck ok)
open ClosureCertificatesRaw (fstEqRaw polyFstEqRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Table := List (ℕ × ℕ × ℕ)

private def Fits (E F : Edges) (T : Table) : Prop :=
  (∀ e ∈ E, (∃ a ∈ T, a.1 = e.1) ∧ ∃ b ∈ T, b.1 = e.2) ∧
  ∀ a ∈ T, ∀ b ∈ T, a.1 ≤ b.1 →
    (a.2.1 ≤ b.2.2 ∧ b.2.1 ≤ a.2.2 ↔
      a.1 = b.1 ∨ ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) ∨ (a.1, b.1) ∈ F)

open GraphColoring.Verification in
private theorem identity_coloring (n : ℕ) (E : Edges) :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hn, he⟩
  have hr := recs_map E id
  simp only [List.map_id, id_eq] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e h => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hd, -⟩ := he e h
    exact ⟨hu, hv, hu, hv, hd, hd⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hn
    rw [pairOk_iff]
    refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (he a ha).2.2.2 ?_, id, id, id, id⟩
    rwa [show (a.2, a.1) = b from Prod.ext h.2 h.1]

/-- Repeated keys cause no ambiguity: every choice of one row per key passes the pair tests. -/
private theorem realize {n K : ℕ} {E F : Edges} {T : Table}
    (budget : F.length ≤ K) (fit : Fits E F T) : IntervalGraphCompletionFeasible (n, E, K) := by
  classical
  let G := Graph (n, E, K)
  let has (v : Fin n) := ∃ p : ℕ × ℕ, (v.val, p) ∈ T
  let t (v : Fin n) : ℝ × ℝ := if h : has v then (h.choose.1, h.choose.2)
    else (-((v.val : ℝ) + 1), -((v.val : ℝ) + 1))
  have self (v : Fin n) : (t v).1 ≤ (t v).2 := by
    by_cases h : has v
    · have ha := h.choose_spec
      have := ((fit.2 _ ha _ ha le_rfl).mpr (Or.inl rfl)).1
      simpa [t, h] using this
    simp [t, h]
  let H : SimpleGraph (Fin n) := {
    Adj u v := u ≠ v ∧ (t u).1 ≤ (t v).2 ∧ (t v).1 ≤ (t u).2
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have ordered (u v : Fin n) (hlt : u < v) :
      (G.Adj u v → H.Adj u v) ∧ (H.Adj u v → G.Adj u v ∨ (u.val, v.val) ∈ F) := by
    have input : G.Adj u v ↔ (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
      (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right hlt.ne)
    have active (i j : Fin n) (h : (i.val, j.val) ∈ E) : has i ∧ has j := by
      obtain ⟨⟨⟨_, a⟩, ha, hi⟩, ⟨_, b⟩, hb, hj⟩ := fit.1 _ h
      exact ⟨⟨a, by rw [← show _ = i.val from hi]; exact ha⟩,
        ⟨b, by rw [← show _ = j.val from hj]; exact hb⟩⟩
    have needed (h : G.Adj u v) : has u ∧ has v :=
      (input.mp h).elim (active u v) fun k => (active v u k).symm
    have lt : u.val < v.val := hlt
    by_cases hu : has u <;> by_cases hv : has v
    · have h := fit.2 _ hu.choose_spec _ hv.choose_spec lt.le
      simp only [lt.ne, false_or, ← input] at h
      change (G.Adj u v → u ≠ v ∧ _ ∧ _) ∧ ((u ≠ v ∧ _ ∧ _) → _)
      simp only [t, hu, hv, ↓reduceDIte, Nat.cast_le, and_iff_right hlt.ne]
      exact ⟨fun e => h.mpr (Or.inl e), h.mp⟩
    · refine ⟨fun e => (hv (needed e).2).elim, fun e => ?_⟩
      have h := e.2.1
      simp [t, hu, hv] at h
      linarith [Nat.cast_nonneg (α := ℝ) hu.choose.1]
    · refine ⟨fun e => (hu (needed e).1).elim, fun e => ?_⟩
      have h := e.2.2
      simp [t, hu, hv] at h
      linarith [Nat.cast_nonneg (α := ℝ) hv.choose.1]
    · refine ⟨fun e => (hu (needed e).1).elim, fun e => ?_⟩
      have h := e.2.1
      simp [t, hu, hv] at h
      linarith [show (u.val : ℝ) < v.val from Nat.cast_lt.mpr lt]
  refine ⟨H, ?_, ?_, fun v => (t v).1, fun v => (t v).2, self, ?_⟩
  · intro u v h
    rcases lt_or_gt_of_ne h.ne with hlt | hlt
    · exact (ordered u v hlt).1 h
    exact ((ordered v u hlt).1 h.symm).symm
  · let A := (fun p : ℕ × ℕ => s(p.1, p.2)) '' (↑F.toFinset : Set (ℕ × ℕ))
    have bound : A.ncard ≤ K := by
      refine le_trans (Set.ncard_image_le F.toFinset.finite_toSet) ?_
      rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le F).trans budget
    apply le_trans _ bound
    apply Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val) _
      (Sym2.map.injective Fin.val_injective).injOn
    rintro ⟨u, v⟩ ⟨(h : H.Adj u v), (hn : ¬G.Adj u v)⟩
    rcases lt_or_gt_of_ne h.ne with hlt | hlt
    · exact ⟨(u.val, v.val), List.mem_toFinset.mpr (((ordered u v hlt).2 h).resolve_left hn), rfl⟩
    exact ⟨(v.val, u.val), List.mem_toFinset.mpr (((ordered v u hlt).2 h.symm).resolve_left
      (fun e => hn e.symm)), Sym2.eq_swap⟩
  · intro u v h
    rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
    simp only [self, true_and, and_true]
    exact and_iff_right h

/-! ### A short certificate from a real representation -/

private theorem list_cost {α : Type} [BitstringEncoding α] (xs : List α) (b : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    omega

private theorem compress {n K : ℕ} {E : Edges} {x : List Bool}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (yes : IntervalGraphCompletionFeasible (n, E, K)) :
    ∃ (T : Table) (F : Edges), F.length ≤ K ∧ Fits E F T ∧
      (bitEncode (T, F)).length ≤ 100 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨H, sub, budget, l, r, lr, repr⟩ := yes
  let G := Graph (n, E, K)
  let ends (e : {p // p ∈ E}) : List (Fin n) :=
    [⟨e.val.1, (hw.1.2 _ e.property).1⟩, ⟨e.val.2, (hw.1.2 _ e.property).2.1⟩]
  let S := (E.attach.flatMap ends).toFinset
  have small : S.card ≤ 2 * x.length := by
    apply (List.toFinset_card_le _).trans
    simpa [List.length_flatMap, ends, mul_comm] using
      Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx)
  let below (z : ℝ) := Finset.univ.filter (fun v => l v ≤ z)
  have rank (u v : Fin n) : (below (l u)).card ≤ (below (r v)).card ↔ l u ≤ r v := by
    refine ⟨fun h => ?_, fun h => Finset.card_le_card (Finset.monotone_filter_right _
      (fun _ _ hi => hi.trans h))⟩
    by_contra! he
    apply h.not_gt
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hi => hi.trans he.le), fun back => ?_⟩
    exact he.not_ge (Finset.mem_filter.mp (back (show u ∈ below (l u) by simp [below]))).2
  let row (u : Fin n) := (u.val, (below (l u)).card, (below (r u)).card)
  let D := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ ¬G.Adj p.1 p.2
  let edge (p : Fin n × Fin n) := (p.1.val, p.2.val)
  have cost : D.card ≤ K := by
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_) budget
    · exact fun p hp => (Finset.mem_filter.mp hp).2.2
    · intro a ha b hb eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact Prod.ext h.1 h.2
      have lt := (Finset.mem_filter.mp ha).2.1
      rw [h.1, h.2] at lt
      exact (lt.not_ge (Finset.mem_filter.mp hb).2.1.le).elim
  refine ⟨S.toList.map row, D.toList.map edge, by simpa using cost, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    have mem (v : Fin n) (h : v ∈ ends ⟨e, he⟩) : row v ∈ S.toList.map row :=
      List.mem_map_of_mem (Finset.mem_toList.mpr (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, List.mem_attach _ _, h⟩)))
    exact ⟨⟨_, mem ⟨e.1, (hw.1.2 _ he).1⟩ (by simp [ends]), rfl⟩,
      _, mem ⟨e.2, (hw.1.2 _ he).2.1⟩ (by simp [ends]), rfl⟩
  · intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    simp only [row, rank, List.mem_map, Finset.mem_toList] at hu hv ⊢
    intro le
    rcases le.eq_or_lt with eq | lt
    · obtain rfl := Fin.ext eq
      simp [lr]
    have uv : u < v := lt
    have h := repr u v uv.ne
    rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff] at h
    simp only [lr, true_and, and_true] at h
    have adj : G.Adj u v ↔ (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
      (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right uv.ne)
    rw [← h, ← adj, or_iff_right lt.ne]
    constructor
    · intro hh
      by_cases g : G.Adj u v
      · exact Or.inl g
      exact Or.inr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, uv, hh, g⟩, rfl⟩
    · rintro (g | ⟨⟨i, j⟩, hij, eq⟩)
      · exact sub g
      obtain rfl : i = u := Fin.ext (congrArg Prod.fst eq)
      obtain rfl : j = v := Fin.ext (congrArg Prod.snd eq)
      exact (Finset.mem_filter.mp hij).2.2.1
  · have sz : n.size ≤ x.length + 1 := by
      obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, show decodeNat p = n from Option.some.inj hp] at h
      simp only [List.length_append, length_delimit]
      omega
    have hr := list_cost (S.toList.map row) (5 * (x.length + 1) + 2) (by
      intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      have bound (z : ℝ) : (below z).card.size ≤ x.length + 1 :=
        (Nat.size_le_size (show (below z).card ≤ n by simpa using (below z).card_le_univ)).trans sz
      have := bound (l u)
      have := bound (r u)
      have := Nat.size_le_size u.isLt.le
      change (delimit (bitEncode u.val) ++
        bitEncode ((below (l u)).card, (below (r u)).card)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp
      omega)
    have hf := list_cost (D.toList.map edge) (3 * (x.length + 1) + 1) (by
      intro p hp
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp [edge]
      have := Nat.size_le_size a.1.isLt.le
      have := Nat.size_le_size a.2.isLt.le
      omega)
    have hd : D.card ≤ 2 * x.length * (2 * x.length) := by
      apply (Finset.card_filter_le ..).trans
      rw [Finset.card_product]
      exact Nat.mul_le_mul small small
    rw [List.length_map, Finset.length_toList] at hr hf
    change (delimit (bitEncode (S.toList.map row)) ++ bitEncode (D.toList.map edge)).length ≤ _
    rw [List.length_append, length_delimit]
    have := hr.trans (Nat.mul_le_mul_right _ small)
    have := hf.trans (Nat.mul_le_mul_right _ hd)
    nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### Checking framed bit strings -/

private abbrev Word := List Bool

private def matchesEdge (q p : Word) : Bool :=
  fstEqRaw (firstFrame q) p && decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private def occurs (u v es : Word) : Bool := anyF matchesEdge (delimit u ++ v) es

private def bothPresent (t p : Word) : Bool :=
  anyF fstEqRaw (firstFrame p) t && anyF fstEqRaw (afterFrame p) t

/-- Context: a row, the input list and the extra list. Test only in increasing key order. -/
private def agree (c b : Word) : Bool :=
  let a := firstFrame c
  let es := firstFrame (afterFrame c)
  let fs := afterFrame (afterFrame c)
  let u := firstFrame a
  let v := firstFrame b
  let apart :=
    decide (decodeNat (afterFrame (afterFrame a)) < decodeNat (firstFrame (afterFrame b))) ||
    decide (decodeNat (afterFrame (afterFrame b)) < decodeNat (firstFrame (afterFrame a)))
  decide (decodeNat v < decodeNat u) ||
    ((!apart) == (decide (decodeNat u = decodeNat v) ||
      (occurs u v es || occurs v u es) || occurs u v fs))

private def sweep (c a : Word) : Bool :=
  allF agree (delimit a ++ (delimit (firstFrame c) ++ afterFrame (afterFrame c)))
    (firstFrame (afterFrame c))

private def accepts (q : Word × Word) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let t := firstFrame q.2
  (bitDecode (α := IntervalGraphCompletionInstance) q.1).isSome &&
    (bitDecode (α := Table × Edges) q.2).isSome &&
    gcCheck (delimit n ++ (delimit es ++ n)) es && !k.isEmpty &&
    !frameLt k (afterFrame q.2) && allF bothPresent t es && allF sweep (delimit es ++ q.2) t

private theorem forall_frames {α : Type} [BitstringEncoding α] {xs c : Word} {l : List α}
    {p : Word → Word → Bool} {P : α → Prop} (h : bitDecode xs = some l)
    (hp : ∀ b a, bitDecode b = some a → (p c b = true ↔ P a)) :
    allF p c xs = true ↔ ∀ a ∈ l, P a := by
  classical
  rw [allF_decode h (Q := fun a => decide (P a)) (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp b a hb])]
  simp [List.all_eq_true]

private theorem occurs_iff {es : Word} {E : Edges} (he : bitDecode es = some E) (u v : Word) :
    occurs u v es = true ↔ (decodeNat u, decodeNat v) ∈ E := by
  unfold occurs
  rw [anyF_decode he (Q := fun p => decide (p.1 = decodeNat u) && decide (p.2 = decodeNat v))
    (fun b p hb => by
      simp only [matchesEdge, fstEqRaw, firstFrame_delimit, afterFrame_delimit,
        Option.some.inj (decode_pair_fields hb).1, Option.some.inj (decode_pair_fields hb).2])]
  simp [List.any_eq_true]

private theorem accepts_iff {x w : Word} {n K : ℕ} {E F : Edges} {T : Table}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (T, F)) :
    accepts (x, w) = true ↔ WellFormed (n, E, K) ∧ F.length ≤ K ∧ Fits E F T := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨ht, hf⟩ := decode_pair_fields hw
  have gc : gcCheck (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) (firstFrame (afterFrame x)) =
      ok n n E E := by
    simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, Option.map_some, hn, he]
  have covered : allF bothPresent (firstFrame w) (firstFrame (afterFrame x)) = true ↔
      ∀ e ∈ E, (∃ a ∈ T, a.1 = e.1) ∧ ∃ b ∈ T, b.1 = e.2 := by
    refine forall_frames he fun b e hb => ?_
    have key (u : Word) : anyF fstEqRaw u (firstFrame w) = true ↔
        ∃ a ∈ T, a.1 = decodeNat u := by
      rw [anyF_decode ht (Q := fun a => decide (a.1 = decodeNat u)) (fun z a hz => by
        rw [fstEqRaw, Option.some.inj (decode_pair_fields hz).1])]
      simp [List.any_eq_true]
    rw [bothPresent, Bool.and_eq_true, key, key, Option.some.inj (decode_pair_fields hb).1,
      Option.some.inj (decode_pair_fields hb).2]
  simp only [accepts, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, gc,
    identity_coloring, Bool.not_eq_true', Bool.eq_false_iff, List.isEmpty_iff,
    ← decodeNat_eq_zero_iff, frameLt_decode hf, Option.some.inj hk, decide_eq_true_eq,
    not_lt, Nat.pos_iff_ne_zero, ne_eq, covered, Fits, WellFormed, GraphColoring.WellFormed,
    and_assoc]
  repeat' apply and_congr_right' _
  refine forall_frames ht fun a i hi => ?_
  simp only [sweep, firstFrame_delimit, afterFrame_delimit]
  refine forall_frames ht fun b j hj => ?_
  obtain ⟨hi₁, hi₂⟩ := decode_pair_fields hi
  obtain ⟨hj₁, hj₂⟩ := decode_pair_fields hj
  have beq (p q : Bool) : (p == q) = true ↔ (p = true ↔ q = true) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [agree, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, beq,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, occurs_iff he, occurs_iff hf,
    decide_eq_true_eq, Option.some.inj hi₁, Option.some.inj hj₁,
    Option.some.inj (decode_pair_fields hi₂).1, Option.some.inj (decode_pair_fields hi₂).2,
    Option.some.inj (decode_pair_fields hj₂).1, Option.some.inj (decode_pair_fields hj₂).2]
  grind

private theorem fast_agree : IsPolyTime fun s => agree (firstFrame s) (afterFrame s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have matchEdge : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFstEqRaw (fst.comp fst) snd) (polyNatEq (snd.comp snd) (fst.comp snd))
  have a := fst.comp fst
  have lists := fst.comp snd
  have u := a.comp fst
  have v := snd.comp fst
  have uv := polyPack u v
  have input := combine Bool.or (polyAnyF matchEdge uv (lists.comp fst))
    (polyAnyF matchEdge (polyPack v u) (lists.comp fst))
  have hit := combine Bool.or (combine Bool.or (polyNatEq u v) input)
    (polyAnyF matchEdge uv (lists.comp snd))
  have l := a.comp snd
  have r := snd.comp snd
  have apart := combine Bool.or (polyNatLt (l.comp snd) (r.comp fst))
    (polyNatLt (r.comp snd) (l.comp fst))
  exact combine Bool.or (polyNatLt v u) (combine (· == ·) (polyNotB apart) hit)

private theorem fast_accepts : IsPolyTime accepts := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have key : IsPolyTime fun s => fstEqRaw (firstFrame s) (afterFrame s) := polyFstEqRaw fst snd
  have endpoints : IsPolyTime fun s => bothPresent (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF key (snd.comp fst) fst) (polyAnyF key (snd.comp snd) fst)
  have tail := fst.comp snd
  have rows : IsPolyTime fun s => sweep (firstFrame s) (afterFrame s) :=
    polyAllF fast_agree (polyPack snd (polyPack (fst.comp fst) (tail.comp snd))) (tail.comp fst)
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := fst.comp readBits
  have w := snd.comp readBits
  have n := x.comp fst
  have es := (x.comp snd).comp fst
  have k := (x.comp snd).comp snd
  have t := w.comp fst
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have edges := polyDecodable_list pair
  have decX := polyDecodable_prod nat (polyDecodable_prod edges nat)
  have decW := polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat pair)) edges
  have graphTest := (StreamScan.polyPair (polyPack n (polyPack es n)) es).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have valid := combine Bool.and (combine Bool.and (decX _ x) (decW _ w)) graphTest
  have budget := combine Bool.and (combine Bool.and valid (polyNotB (k.comp polyIsEmpty)))
    (polyNotB (polyFrameLt k (w.comp snd)))
  have test := combine Bool.and (combine Bool.and budget (polyAllF endpoints t es))
    (polyAllF rows (polyPack es w) t)
  refine Complexity.KeyTheorems.PHCollapse.polyFromRaw test ?_
  intro q
  change accepts (StreamScan.unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = accepts q
  simp only [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

/-- **INTERVAL GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem intervalGraphCompletion_mem_NP :
    intervalGraphCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, accepts, fast_accepts, fun x => ?_⟩
  unfold intervalGraphCompletionDec
  match hx : bitDecode (α := IntervalGraphCompletionInstance) x with
  | none => simp [accepts, hx]
  | some (n, E, K) =>
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨T, F, hk, fit, short⟩ := compress hx hw h
      exact ⟨bitEncode (T, F), by simpa using short,
        (accepts_iff hx (bitDecode_bitEncode (T, F))).mpr ⟨hw, hk, fit⟩⟩
    · rintro ⟨w, -, ha⟩
      match hw : bitDecode (α := Table × Edges) w with
      | none => simp [accepts, hw] at ha
      | some (T, F) =>
        obtain ⟨valid, budget, fit⟩ := (accepts_iff hx hw).mp ha
        exact ⟨valid, realize budget fit⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
