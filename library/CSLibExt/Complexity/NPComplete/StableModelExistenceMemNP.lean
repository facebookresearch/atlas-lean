/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# STABLE MODEL EXISTENCE belongs to NP

A certificate lists the atoms of a stable model `M`, each with a rank. The check `check P c` asks
that every rule of `P` holds in `M` (a negated atom lies in `M`, a positive body atom does not, or
the head does), and that every listed atom `a` is supported: some rule with head `a` has no
negated atom in `M`, and each of its positive body atoms is listed with a smaller rank than `a`.

* `check_sound`: the first condition says that `M` is closed under the forward-chaining step of
  the reduct `P^M` (`mem_derive_reduct`), so the least model of `P^M` lies in `M`
  (`Cslib.Algorithms.SAT.Horn.close_subset`); the second puts every atom of `M` in the least
  model, by induction on the rank (`Cslib.Algorithms.SAT.Horn.derive_close_subset`). So `M` is
  the least model of `P^M`.
* `check_complete`: a stable model passes with ranks given by the stages of forward chaining from
  the empty set (`stage`, `rank`). A rank is at most the size of the model, and the model consists
  of heads of rules, so the certificate has at most `6 (|x| + 1)²` bits on an encoding `x`
  (`length_certOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`; it only compares binary numbers, so the input
  may write them in more than one way (`checkRaw_eq`).
* `stableModelExistence_mem_NP`: STABLE MODEL EXISTENCE belongs to NP.

The three declarations in the section Copied from other modules, `belowRaw`, `verify` and
`polyVerify`, copy or adapt private declarations of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the proof of
`stableModelExistence_mem_NP` follows that module's final proof.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Cslib.Logic.LegacyPL (CNF)
open Cslib.Algorithms.SAT.Horn (derive close mem_derive derive_mono derive_subset_vars
  derive_close_subset close_subset)

/-! ### The check on decoded instances -/

/-- `a` is the atom of an entry of the certificate. -/
private def inM (c : List (ℕ × ℕ)) (a : ℕ) : Bool := c.any fun u => decide (u.1 = a)

/-- The rule `r` holds in the atoms of `c`: a negated atom is among them, or a positive body atom
is not, or the head is. -/
private def closedOk (c : List (ℕ × ℕ)) (r : ℕ × List ℕ × List ℕ) : Bool :=
  r.2.2.any (inM c) || r.2.1.any (fun b => !inM c b) || inM c r.1

/-- The entry `t` is supported: some rule with head `t.1` has no negated atom among the atoms of
`c`, and every positive body atom is the atom of an entry of smaller rank. -/
private def supportOk (P : StableModelExistenceInstance) (c : List (ℕ × ℕ)) (t : ℕ × ℕ) : Bool :=
  P.any fun r => decide (r.1 = t.1) && r.2.2.all (fun x => !inM c x) &&
    r.2.1.all fun b => c.any fun u => decide (u.1 = b) && decide (u.2 < t.2)

/-- The check: every rule holds in the atoms of the certificate, and every entry is supported. -/
private def check (P : StableModelExistenceInstance) (c : List (ℕ × ℕ)) : Bool :=
  P.all (closedOk c) && c.all (supportOk P c)

/-! ### The reduct -/

private theorem inM_iff {c : List (ℕ × ℕ)} {a : ℕ} :
    inM c a = true ↔ a ∈ (c.map Prod.fst).toFinset := by
  simp only [inM, List.any_eq_true, decide_eq_true_eq, List.mem_toFinset, List.mem_map]

-- The forward-chaining step of the reduct: the heads of the rules that survive the reduct and
-- whose positive bodies lie in `T`. (`DefiniteStableModel` and `StableModelsMinimal` prove this
-- step privately for programs given as a `NormalProgram`.)
private theorem mem_derive_reduct {P : StableModelExistenceInstance} {M T : Finset ℕ} {x : ℕ} :
    x ∈ derive (reduct P M) T ↔
      ∃ r ∈ P, (∀ y ∈ r.2.2, y ∉ M) ∧ (∀ b ∈ r.2.1, b ∈ T) ∧ r.1 = x := by
  simp only [mem_derive, reduct, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, ⟨hr, hneg⟩, rfl⟩, hbody, hx⟩
    simp only [List.forall_mem_cons, List.forall_mem_map] at hbody
    exact ⟨r, hr, hneg, fun b hb => hbody.2 b hb trivial, (by simpa using hx : x = r.1).symm⟩
  · rintro ⟨r, hr, hneg, hpos, rfl⟩
    exact ⟨_, ⟨r, ⟨hr, hneg⟩, rfl⟩, by simpa using hpos, by simp⟩

-- `M` is a stable model when it is closed under the reduct's step and lies in the least model.
private theorem isStableModel_of {P : StableModelExistenceInstance} {M : Finset ℕ}
    (hd : derive (reduct P M) M ⊆ M) (hs : M ⊆ close (reduct P M) ∅) : IsStableModel P M :=
  (close_subset (Finset.empty_subset M) hd).antisymm hs

/-! ### Soundness -/

/-- **Soundness.** A passing certificate lists the atoms of a stable model. -/
private theorem check_sound {P : StableModelExistenceInstance} {c : List (ℕ × ℕ)}
    (h : check P c = true) :
    IsStableModel P (c.map Prod.fst).toFinset := by
  set M := (c.map Prod.fst).toFinset
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hcl, hsup⟩ := h
  apply isStableModel_of
  · intro x hx
    obtain ⟨r, hr, hneg, hpos, rfl⟩ := mem_derive_reduct.1 hx
    have := hcl r hr
    simp only [closedOk, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', inM_iff] at this
    rcases this with (⟨y, hy, hyM⟩ | ⟨b, hb, hbM⟩) | hh
    · exact absurd hyM (hneg y hy)
    · have := inM_iff.2 (hpos b hb)
      simp_all
    · exact hh
  · -- An entry of rank below `n` has its atom in the least model, by induction on `n`.
    have key : ∀ n, ∀ t ∈ c, t.2 < n → t.1 ∈ close (reduct P M) ∅ := by
      intro n
      induction n with
      | zero => intro t _ h; omega
      | succ n ih =>
        intro t ht hlt
        have := hsup t ht
        simp only [supportOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.not_eq_true'] at this
        obtain ⟨r, hr, ⟨hhead, hneg⟩, hpos⟩ := this
        apply derive_close_subset
        rw [mem_derive_reduct]
        refine ⟨r, hr, fun y hy hyM => ?_, fun b hb => ?_, hhead⟩
        · have h1 := hneg y hy
          have h2 := inM_iff.2 hyM
          simp_all
        · obtain ⟨u, hu, hub, hut⟩ := hpos b hb
          rw [← hub]
          exact ih u hu (by omega)
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact key (t.2 + 1) t ht (by omega)

/-! ### Completeness -/

/-- The stages of forward chaining from the empty set. -/
private def stage (φ : CNF) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => stage φ n ∪ derive φ (stage φ n)

private theorem stage_mono (φ : CNF) : Monotone (stage φ) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

private theorem stage_subset_close (φ : CNF) : ∀ n, stage φ n ⊆ close φ ∅
  | 0 => Finset.empty_subset _
  | n + 1 => Finset.union_subset (stage_subset_close φ n)
      ((derive_mono (stage_subset_close φ n)).trans (derive_close_subset φ ∅))

-- Finitely many atoms reached at some stages are all reached at one stage.
private theorem exists_stage_of_list (φ : CNF) : ∀ C : List (ℕ × Bool),
    (∀ l ∈ C, l.2 = false → ∃ n, l.1 ∈ stage φ n) →
      ∃ N, ∀ l ∈ C, l.2 = false → l.1 ∈ stage φ N
  | [], _ => ⟨0, by simp⟩
  | l :: C, h => by
    obtain ⟨N, hN⟩ := exists_stage_of_list φ C fun l' hl' => h l' (by simp [hl'])
    by_cases hl : l.2 = false
    · obtain ⟨n, hn⟩ := h l (by simp) hl
      refine ⟨max N n, fun l' hl' h' => ?_⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact stage_mono φ (le_max_right _ _) hn
      · exact stage_mono φ (le_max_left _ _) (hN l' hl' h')
    · refine ⟨N, fun l' hl' h' => ?_⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact absurd h' hl
      · exact hN l' hl' h'

-- Every atom of the least model is reached at some stage.
private theorem exists_stage {φ : CNF} {a : ℕ} (ha : a ∈ close φ ∅) : ∃ n, a ∈ stage φ n := by
  classical
  have hT : derive φ (φ.vars.filter fun a => ∃ n, a ∈ stage φ n) ⊆
      φ.vars.filter fun a => ∃ n, a ∈ stage φ n := by
    intro x hx
    obtain ⟨C, hC, hbody, hxC⟩ := mem_derive.1 hx
    obtain ⟨N, hN⟩ := exists_stage_of_list φ C fun l hl hl2 =>
      (Finset.mem_filter.1 (hbody l hl hl2)).2
    exact Finset.mem_filter.2 ⟨derive_subset_vars φ _ hx, N + 1,
      Finset.mem_union_right _ (mem_derive.2 ⟨C, hC, hN, hxC⟩)⟩
  exact (Finset.mem_filter.1 (close_subset (Finset.empty_subset _) hT ha)).2

-- Once a stage repeats, the stages stay constant.
private theorem stage_stable (φ : CNF) {m : ℕ} (h : stage φ (m + 1) = stage φ m) :
    ∀ j, m ≤ j → stage φ j = stage φ m := by
  intro j hj
  induction hj with
  | refl => rfl
  | step _ ih =>
    change stage φ _ ∪ derive φ (stage φ _) = _
    rw [ih]
    exact h

open Classical in
/-- The rank of an atom: the first stage that reaches it. -/
private noncomputable def rank (φ : CNF) (a : ℕ) : ℕ :=
  if h : ∃ n, a ∈ stage φ n then Nat.find h else 0

private theorem rank_spec {φ : CNF} {a : ℕ} (h : ∃ n, a ∈ stage φ n) :
    a ∈ stage φ (rank φ a) ∧ ∀ m, a ∈ stage φ m → rank φ a ≤ m := by
  classical
  simp only [rank, h, ↓reduceDIte]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

-- Each stage below the rank of an atom adds an atom, so the rank is at most the size of the
-- least model.
private theorem rank_le_card {φ : CNF} {a : ℕ} (h : ∃ n, a ∈ stage φ n) :
    rank φ a ≤ (close φ ∅).card := by
  obtain ⟨ha, hmin⟩ := rank_spec h
  have key : ∀ m, m ≤ rank φ a → m ≤ (stage φ m).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hsub : stage φ m ⊆ stage φ (m + 1) := Finset.subset_union_left
      have hne : stage φ (m + 1) ≠ stage φ m := by
        intro heq
        have := stage_stable φ heq (rank φ a) (by omega)
        have := hmin m (this ▸ ha)
        omega
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩)
      have := ih (by omega)
      omega
  exact (key _ le_rfl).trans (Finset.card_le_card (stage_subset_close φ _))

/-- The certificate of a stable model: its atoms with their ranks. -/
private noncomputable def certOf (P : StableModelExistenceInstance) (M : Finset ℕ) : List (ℕ × ℕ) :=
  M.toList.map fun a => (a, rank (reduct P M) a)

private theorem atoms_certOf (P : StableModelExistenceInstance) (M : Finset ℕ) :
    ((certOf P M).map Prod.fst).toFinset = M := by
  simp [certOf, Function.comp_def]

/-- **Completeness.** The certificate of a stable model passes the check. -/
private theorem check_complete {P : StableModelExistenceInstance} {M : Finset ℕ}
    (h : IsStableModel P M) :
    check P (certOf P M) = true := by
  have hM : close (reduct P M) ∅ = M := h
  have hin : ∀ x, inM (certOf P M) x = true ↔ x ∈ M := fun x => by
    rw [inM_iff, atoms_certOf]
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun r hr => ?_, fun t ht => ?_⟩
  · simp only [closedOk, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true']
    by_cases hneg : ∃ y ∈ r.2.2, y ∈ M
    · obtain ⟨y, hy, hyM⟩ := hneg
      exact Or.inl (Or.inl ⟨y, hy, (hin y).2 hyM⟩)
    by_cases hpos : ∃ b ∈ r.2.1, b ∉ M
    · obtain ⟨b, hb, hbM⟩ := hpos
      refine Or.inl (Or.inr ⟨b, hb, ?_⟩)
      cases hb' : inM (certOf P M) b
      · rfl
      · exact absurd ((hin b).1 hb') hbM
    simp only [not_exists, not_and, not_not] at hneg hpos
    refine Or.inr ((hin _).2 ?_)
    have hcl : derive (reduct P M) M ⊆ M := by
      have := derive_close_subset (reduct P M) ∅
      rwa [hM] at this
    exact hcl (mem_derive_reduct.2 ⟨r, hr, fun y hy hyM => hneg y hy hyM, hpos, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    have haM : a ∈ M := Finset.mem_toList.1 ha
    have haC : a ∈ close (reduct P M) ∅ := by rw [hM]; exact haM
    obtain ⟨hs, hmin⟩ := rank_spec (exists_stage haC)
    obtain ⟨m, hm⟩ : ∃ m, rank (reduct P M) a = m + 1 := by
      cases h0 : rank (reduct P M) a with
      | zero => rw [h0] at hs; simp [stage] at hs
      | succ m => exact ⟨m, rfl⟩
    rw [hm] at hs
    have hd : a ∈ derive (reduct P M) (stage (reduct P M) m) := by
      rcases Finset.mem_union.1 hs with h' | h'
      · have := hmin m h'
        omega
      · exact h'
    obtain ⟨r, hr, hneg, hpos, hhead⟩ := mem_derive_reduct.1 hd
    simp only [supportOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true']
    refine ⟨r, hr, ⟨hhead, fun y hy => ?_⟩, fun b hb => ?_⟩
    · cases hy' : inM (certOf P M) y
      · rfl
      · exact absurd ((hin y).1 hy') (hneg y hy)
    · have hbM : b ∈ M := by
        have := stage_subset_close _ m (hpos b hb)
        rwa [hM] at this
      refine ⟨(b, rank (reduct P M) b), List.mem_map.2 ⟨b, Finset.mem_toList.2 hbM, rfl⟩, rfl, ?_⟩
      have := (rank_spec ⟨m, hpos b hb⟩).2 m (hpos b hb)
      simp only
      omega

/-! ### Copied from other modules

The three declarations of this section copy or adapt private declarations of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; `verify` and `polyVerify` take the
raw check as an argument. -/

-- Adapted from the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP`, with `<` for the rank.
/-- The raw certificate entry `u` gives the atom `b` a rank below `k`, read on
`delimit (delimit b ++ k) ++ u`. -/
private def belowRaw (ctx u : List Bool) : Bool :=
  decide (decodeNat (firstFrame u) = decodeNat (firstFrame ctx)) &&
    decide (decodeNat (afterFrame u) < decodeNat (afterFrame ctx))

-- Copy of the private `verify` of `ConjunctiveBooleanQueryMemNP`, with its docstring, for a raw
-- check given as an argument.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (checkRaw : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := StableModelExistenceInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome && checkRaw q.1 q.2

-- Copy of the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`, for a raw check given as an
-- argument.
private theorem polyVerify {checkRaw : List Bool → List Bool → Bool}
    (hcheck : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => checkRaw (X s) (W s)) : IsPolyTime (verify checkRaw) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable StableModelExistenceInstance :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)))
  have hcert : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hcheck hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The check on raw bit strings -/

/-- The raw atom `a` is the atom of the raw certificate entry `t`. -/
private def eqAtomRaw (a t : List Bool) : Bool := decide (decodeNat (firstFrame t) = decodeNat a)

/-- `inM`, read on the raw certificate `W` and the raw atom `a`. -/
private def inMRaw (W a : List Bool) : Bool := anyF eqAtomRaw a W

/-- `closedOk`, read on the raw certificate `W` and the raw rule `r`. -/
private def closedRaw (W r : List Bool) : Bool :=
  anyF inMRaw W (afterFrame (afterFrame r)) ||
    anyF (fun W b => !inMRaw W b) W (firstFrame (afterFrame r)) || inMRaw W (firstFrame r)

/-- Some entry of the raw certificate `W` gives the atom `b` a rank below that of the entry `t`,
read on `delimit (delimit t ++ W) ++ b`. -/
private def lowerRaw (ctx b : List Bool) : Bool :=
  anyF belowRaw (delimit b ++ afterFrame (firstFrame ctx)) (afterFrame ctx)

/-- The raw rule `r` supports the entry `t` of the raw certificate `W`, read on
`delimit (delimit t ++ W) ++ r`. -/
private def ruleSupRaw (ctx r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame (firstFrame ctx))) &&
    allF (fun W x => !inMRaw W x) (afterFrame ctx) (afterFrame (afterFrame r)) &&
    allF lowerRaw ctx (firstFrame (afterFrame r))

/-- `supportOk`, read on `delimit (delimit W ++ x) ++ t` for the raw instance `x`. -/
private def supRaw (ctx t : List Bool) : Bool :=
  anyF ruleSupRaw (delimit t ++ firstFrame ctx) (afterFrame ctx)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF closedRaw w x && allF supRaw (delimit w ++ x) w

private theorem inMRaw_eq {W : List Bool} {c : List (ℕ × ℕ)} (h : bitDecode W = some c)
    (a : List Bool) :
    inMRaw W a = inM c (decodeNat a) := by
  rw [inMRaw, anyF_decode h (Q := fun u => decide (u.1 = decodeNat a)) fun t u ht => by
    rw [eqAtomRaw, Option.some.inj (decode_pair_fields ht).1]]
  rfl

private theorem closedRaw_eq {W r : List Bool} {c : List (ℕ × ℕ)} {rl : ℕ × List ℕ × List ℕ}
    (hW : bitDecode W = some c) (hr : bitDecode r = some rl) : closedRaw W r = closedOk c rl := by
  obtain ⟨hh, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hB, hC⟩ := decode_pair_fields hr₁
  rw [closedRaw, closedOk,
    anyF_decode hC (Q := inM c) fun x n hx => by rw [inMRaw_eq hW, Option.some.inj hx],
    anyF_decode hB (Q := fun b => !inM c b) fun x n hx => by rw [inMRaw_eq hW, Option.some.inj hx],
    inMRaw_eq hW, Option.some.inj hh]

private theorem supRaw_eq {W x t : List Bool} {c : List (ℕ × ℕ)} {P : StableModelExistenceInstance}
    {tt : ℕ × ℕ} (hW : bitDecode W = some c) (hx : bitDecode x = some P)
    (ht : bitDecode t = some tt) : supRaw (delimit W ++ x) t = supportOk P c tt := by
  obtain ⟨ha, hk⟩ := decode_pair_fields ht
  rw [supRaw, firstFrame_delimit, afterFrame_delimit, supportOk]
  refine anyF_decode hx fun r rl hr => ?_
  obtain ⟨hh, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hB, hC⟩ := decode_pair_fields hr₁
  rw [ruleSupRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hh, Option.some.inj ha,
    allF_decode hC (Q := fun x => !inM c x) fun y n hy => by rw [inMRaw_eq hW, Option.some.inj hy]]
  congr 1
  refine allF_decode hB fun b n hb => ?_
  rw [lowerRaw, firstFrame_delimit, afterFrame_delimit]
  refine anyF_decode hW fun u uu hu => ?_
  obtain ⟨hu₁, hu₂⟩ := decode_pair_fields hu
  rw [belowRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu₁, Option.some.inj hu₂,
    Option.some.inj hb, Option.some.inj hk]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {P : StableModelExistenceInstance} {c : List (ℕ × ℕ)}
    (hx : bitDecode x = some P) (hw : bitDecode w = some c) : checkRaw x w = check P c := by
  rw [checkRaw, check, allF_decode hx fun r rl hr => closedRaw_eq hw hr,
    allF_decode hw fun t tt ht => supRaw_eq hw hx ht]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- Membership of a raw atom in a raw certificate.
  have hin : ∀ {V a : List Bool → List Bool}, IsPolyTime V → IsPolyTime a →
      IsPolyTime fun s => inMRaw (V s) (a s) := fun hV ha =>
    polyAnyF (P := eqAtomRaw) (polyNatEq (hA.comp hF) hF) ha hV
  -- The loop bodies, each read on a context frame followed by an item.
  have hclosed : IsPolyTime fun s => closedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyAnyF (hin hF hA) hF ((hA.comp hA).comp hA))
      (polyAnyF (polyNotB (hin hF hA)) hF ((hA.comp hA).comp hF))) (hin hF (hA.comp hF))
  have hbelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hA))
  have hlower : IsPolyTime fun s => lowerRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hbelow (polyPack hA ((hF.comp hF).comp hA)) (hF.comp hA)
  have hrule : IsPolyTime fun s => ruleSupRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hF).comp hF))
      (polyAllF (polyNotB (hin hF hA)) (hF.comp hA) ((hA.comp hA).comp hA)))
      (polyAllF hlower hF ((hA.comp hA).comp hF))
  have hsup : IsPolyTime fun s => supRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hrule (polyPack hA (hF.comp hF)) (hF.comp hA)
  exact combine Bool.and (polyAllF hclosed hW hX) (polyAllF hsup (polyPack hW hX) hW)

/-! ### The certificate is short -/

-- The atoms of the least model of a reduct are heads of rules.
private theorem close_subset_heads (P : StableModelExistenceInstance) (M : Finset ℕ) :
    close (reduct P M) ∅ ⊆ (P.map Prod.fst).toFinset :=
  close_subset (Finset.empty_subset _) fun x hx => by
    obtain ⟨r, hr, -, -, rfl⟩ := mem_derive_reduct.1 hx
    exact List.mem_toFinset.2 (List.mem_map_of_mem hr)

-- The binary code of a head is no longer than the input.
private theorem size_head_le {x : List Bool} {P : StableModelExistenceInstance}
    (hx : bitDecode x = some P) {r : ℕ × List ℕ × List ℕ} (hr : r ∈ P) : r.1.size ≤ x.length := by
  have hs := sum_le_of_decode (fun r : ℕ × List ℕ × List ℕ => r.1.size) (fun b rl hb => by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hb
    have h1 : decodeNat p = rl.1 := Option.some.inj hp
    have h2 := FramedCNF.length_normalizeNat_le p
    rw [FramedCNF.normalizeNat_eq_encode_decode, h1, BinaryNatEncoding.length_encodeNat] at h2
    simp only [List.length_append, length_delimit]
    omega) hx
  exact (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hs

-- The certificate of a stable model has at most `6 (|x| + 1)²` bits on an encoding `x`.
private theorem length_certOf_le {x : List Bool} {P : StableModelExistenceInstance} {M : Finset ℕ}
    (hx : bitDecode x = some P) (hM : IsStableModel P M) :
    (bitEncode (certOf P M)).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hMc : close (reduct P M) ∅ = M := hM
  have hcard : M.card ≤ x.length := by
    have h1 := Finset.card_le_card (close_subset_heads P M)
    have h2 := List.toFinset_card_le (P.map Prod.fst)
    have h3 := decoded_list_length_le hx
    rw [hMc] at h1
    simp only [List.length_map] at h2
    omega
  have hent : ∀ e ∈ certOf P M, (bitEncode e).length ≤ 3 * x.length + 1 := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have haC : a ∈ close (reduct P M) ∅ := by rw [hMc]; exact Finset.mem_toList.1 ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (close_subset_heads P M haC))
    have h1 := size_head_le hx hr
    have h2 := rank_le_card (exists_stage haC)
    rw [hMc] at h2
    have h3 : (rank (reduct P M) r.1).size ≤ rank (reduct P M) r.1 :=
      Nat.size_le.2 Nat.lt_two_pow_self
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only
    omega
  have hlen : (certOf P M).length ≤ x.length := by simpa [certOf] using hcard
  have hsum : (bitEncode (certOf P M)).length =
      ((certOf P M).map fun e => 2 * (bitEncode e).length + 1).sum := by
    change (((certOf P M).map bitEncode).map delimit).flatten.length = _
    simp [List.length_flatten, List.map_map, Function.comp_def, length_delimit]
  have hle := List.sum_le_length_nsmul ((certOf P M).map fun e => 2 * (bitEncode e).length + 1)
    (2 * (3 * x.length + 1) + 1) (by
      simp only [List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      have := hent e he
      omega)
  rw [hsum]
  simp only [List.length_map, smul_eq_mul] at hle
  calc _ ≤ (certOf P M).length * (2 * (3 * x.length + 1) + 1) := hle
    _ ≤ x.length * (2 * (3 * x.length + 1) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 6 * (x.length + 1) ^ 2 := by nlinarith

/-- **STABLE MODEL EXISTENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem stableModelExistence_mem_NP :
    stableModelExistenceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify checkRaw,
    polyVerify fun hX hW => polyCheckRaw hX hW, fun x => ?_⟩
  cases hx : bitDecode (α := StableModelExistenceInstance) x with
  | none => simp [stableModelExistenceDec, hx, verify]
  | some P =>
    simp only [stableModelExistenceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨bitEncode (certOf P M), by simpa using length_certOf_le hx hM, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode _),
        check_complete hM]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact ⟨_, check_sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence
