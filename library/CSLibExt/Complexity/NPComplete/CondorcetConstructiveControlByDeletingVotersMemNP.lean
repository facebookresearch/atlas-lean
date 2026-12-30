/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP

An instance `(m, V, c, k)` lists the votes `V` over the candidates `0, …, m - 1`, the
distinguished candidate `c` and the bound `k`. A certificate is a mask of the votes, `true` for a
vote that is kept. The check `check (i, km)` asks that

* each vote lists `m` distinct candidates below `m`, so that it ranks all the candidates, `c < m`
  and `0 < k ≤ |V|`;
* at most `k` votes are deleted;
* for each candidate `d ≠ c` of the first vote, the number of kept votes is below twice the number
  of kept votes that prefer `c` to `d`.

* `check_iff`: a mask passes the check exactly when the instance is well-formed, the mask deletes
  at most `k` votes, and `c` is the Condorcet winner of the kept votes.
* `polyRaw_check`: the check is a raw polynomial-time map on decoded values.
* `condorcetConstructiveControlByDeletingVoters_mem_NP`: the problem belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`; a mask of the votes of an instance is at
  most three times as long as the instance on encodings when it has one bit per vote.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open CondorcetConstructiveControlByAddingVoters (IsCondorcetWinner profile voteOrder)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### The check on decoded instances -/

-- `c` is ranked above `d` in the vote `v`, as in `voteOrder`.
private def prefers (v : List ℕ) (c d : ℕ) : Bool :=
  decide (v.idxOf c < v.idxOf d) || (decide (v.idxOf c = v.idxOf d) && decide (c < d))

-- The votes a mask keeps. A vote past the end of the mask is dropped.
private def kept (V : List (List ℕ)) (km : List Bool) : List (List ℕ) :=
  ((V.zip km).filter (·.2)).map (·.1)

-- The check of a mask of the votes against a decoded instance.
private def check (z : CondorcetConstructiveControlByDeletingVotersInstance × List Bool) : Bool :=
  (z.1.2.1.all fun v => decide (v.length = z.1.1) && (v.all fun a => decide (a < z.1.1)) &&
      decide (v.dedup = v)) &&
    decide (z.1.2.2.1 < z.1.1) && decide (0 < z.1.2.2.2) && decide (z.1.2.2.2 ≤ z.1.2.1.length) &&
    decide (z.1.2.1.length ≤ (kept z.1.2.1 z.2).length + z.1.2.2.2) &&
    (z.1.2.1.headD []).all fun d => decide (d = z.1.2.2.1) || decide ((kept z.1.2.1 z.2).length <
      2 * ((kept z.1.2.1 z.2).filter fun v => prefers v z.1.2.2.1 d).length)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check kept prefers
  fun_prop

/-! ### What the check says -/

private theorem card_supporters (m : ℕ) (E : List (List ℕ)) (a d : Fin m) :
    (supporters (profile m E) a d).card = E.countP fun v => prefers v a d := by
  classical
  conv_rhs => rw [← List.ofFn_getElem (xs := E)]
  rw [List.countP_ofFn]
  congr 1
  ext j
  simp [supporters, profile, voteOrder, prefers]

private theorem kept_sublist (V : List (List ℕ)) (km : List Bool) : (kept V km).Sublist V := by
  induction V generalizing km with
  | nil => simp [kept]
  | cons v V ih =>
    cases km with
    | nil => simp [kept]
    | cons b km =>
      cases b
      · exact (ih km).cons v
      · exact (ih km).cons_cons v

private theorem exists_mask {V' V : List (List ℕ)} (h : V'.Sublist V) :
    ∃ km : List Bool, km.length = V.length ∧ kept V km = V' := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨km, hl, hk⟩ := ih
    exact ⟨false :: km, by simp [hl], by simpa [kept] using hk⟩
  | cons_cons a _ ih =>
    obtain ⟨km, hl, hk⟩ := ih
    refine ⟨true :: km, by simp [hl], ?_⟩
    simp only [kept, List.zip_cons_cons, List.filter_cons_of_pos, List.map_cons] at hk ⊢
    rw [hk]

private theorem perm_range_iff {m : ℕ} {v : List ℕ} : v.Perm (List.range m) ↔
    (v.length = m ∧ ∀ a ∈ v, a < m) ∧ v.Nodup := by
  constructor
  · intro h
    exact ⟨⟨by simp [h.length_eq], fun a ha => List.mem_range.mp (h.subset ha)⟩,
      h.nodup_iff.mpr List.nodup_range⟩
  · rintro ⟨⟨hl, hlt⟩, hnd⟩
    exact (hnd.subperm fun a ha => List.mem_range.mpr (hlt a ha)).perm_of_length_le (by simp [hl])

/-- **The check.** For every instance `i = (m, V, c, k)` and every mask `km`, the check passes
exactly when `i` is well-formed, at most `k` votes are not kept by `km`, and `c` is the Condorcet
winner of the kept votes. -/
private theorem check_iff (i : CondorcetConstructiveControlByDeletingVotersInstance)
    (km : List Bool) : check (i, km) = true ↔ WellFormed i ∧
      i.2.1.length ≤ (kept i.2.1 km).length + i.2.2.2 ∧
        IsCondorcetWinner i.1 (kept i.2.1 km) i.2.2.1 := by
  obtain ⟨m, V, c, k⟩ := i
  simp only [check, WellFormed, perm_range_iff, List.dedup_eq_self, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hperm => and_congr_right fun hc => and_congr_right fun hk =>
    and_congr_right fun hkV => and_congr_right fun _ => ?_
  obtain ⟨v₀, V₁, rfl⟩ := List.exists_cons_of_length_pos (hk.trans_le hkV)
  have hv₀ : v₀.Perm (List.range m) := perm_range_iff.mpr (by simpa [and_assoc] using hperm v₀)
  simp only [List.headD_cons, hv₀.mem_iff, List.mem_range, IsCondorcetWinner, MajorityPrefers,
    Fintype.card_fin, card_supporters, List.countP_eq_length_filter]
  constructor
  · rintro h a d rfl hda
    exact (h d d.2).resolve_left fun he => hda (Fin.ext he)
  · intro h d hd
    exact or_iff_not_imp_left.mpr fun hdc =>
      h ⟨c, hc⟩ ⟨d, hd⟩ rfl fun he => hdc (congrArg Fin.val he)

/-! ### Membership in NP -/

/-- **CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem condorcetConstructiveControlByDeletingVoters_mem_NP :
    condorcetConstructiveControlByDeletingVotersDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (β := List Bool)
    (P := fun i => WellFormed i ∧ CondorcetConstructiveControlByDeletingVotersFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (fun x => ?_) polyRaw_check (fun i km h => ?_) (3 * Polynomial.X) ?_
  · unfold condorcetConstructiveControlByDeletingVotersDec
    split <;> simp_all
  · obtain ⟨hw, hdel, hwin⟩ := (check_iff i km).mp h
    exact ⟨hw, _, kept_sublist _ _, hdel, hwin⟩
  · rintro i ⟨hw, V', hsub, hdel, hwin⟩
    obtain ⟨km, hkm, rfl⟩ := exists_mask hsub
    refine ⟨km, (check_iff i km).mpr ⟨hw, hdel, hwin⟩, ?_⟩
    have h₁ := PolyRaw.length_le_encode_list i.2.1
    have h₂ := PolyRaw.length_encode_fst_le i.2
    have h₃ := PolyRaw.length_encode_snd_le i
    simp only [length_bitEncode_bits, hkm, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters
