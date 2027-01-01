/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Sort

/-!
# Sparse path-decomposition certificates

Shared checks for PATHWIDTH with a binary vertex count. The certificate records time-stamped
bags covering the edges. Its size need not depend on the number of isolated vertices.
`readBags` checks the raw frames and agrees with `bagsOK` on decoded input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBagCertificates

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open PathwidthChordalGraphs (Graph PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/- Check edge coverage, bag sizes and consecutive occurrences in stamp order.
Rows with equal stamps must have the same set of entries. -/
@[expose] public def bagsOK (es : List (ℕ × ℕ)) (K : ℕ) (R : List (ℕ × List ℕ)) : Bool :=
  (es.all fun e => R.any fun b => decide (e.1 ∈ b.2) && decide (e.2 ∈ b.2)) &&
  (R.all fun b => decide (b.2.length ≤ K + 1)) &&
  R.all fun a => R.all fun b => R.all fun c =>
    decide (b.1 < a.1) || decide (c.1 < b.1) ||
      a.2.all fun v => !decide (v ∈ c.2) || decide (v ∈ b.2)

private theorem bagsOK_iff {es : List (ℕ × ℕ)} {K : ℕ} {R : List (ℕ × List ℕ)} :
    bagsOK es K R = true ↔
      (∀ e ∈ es, ∃ b ∈ R, e.1 ∈ b.2 ∧ e.2 ∈ b.2) ∧
      (∀ b ∈ R, b.2.length ≤ K + 1) ∧
      ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 ≤ b.1 → b.1 ≤ c.1 → ∀ v ∈ a.2, v ∈ c.2 → v ∈ b.2 := by
  simp only [bagsOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h a ha b hb c hc hab hbc v hv hv'
    exact (((h a ha b hb c hc).resolve_left (not_or.mpr ⟨not_lt.mpr hab, not_lt.mpr hbc⟩))
      v hv).resolve_left (not_not.mpr hv')
  · intro h a ha b hb c hc
    apply or_iff_not_imp_left.mpr
    simp only [not_or, not_lt]
    rintro ⟨hab, hbc⟩ v hv
    exact or_iff_not_imp_left.mpr fun hv' => h a ha b hb c hc hab hbc v hv (not_not.mp hv')

/-! ### From sparse bags to a path decomposition -/

/- Reserve one extra time per vertex. Its bag is empty if the vertex is already covered. -/
private theorem addMissing {n m K : ℕ} {es : List (ℕ × ℕ)} (B : Fin m → Finset (Fin n))
    (edge : ∀ u v, (Graph (n, es, K)).Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t)
    (run : ∀ v i j k, i ≤ j → j ≤ k → v ∈ B i → v ∈ B k → v ∈ B j)
    (bound : ∀ i, (B i).card ≤ K + 1) : PathwidthChordalGraphsFeasible (n, es, K) := by
  classical
  let X (t : Fin (m + n)) : Finset (Fin n) :=
    if h : t.val < m then B ⟨t.val, h⟩
    else Finset.univ.filter fun v => t.val = m + v.val ∧ ∀ i, v ∉ B i
  have left (t : Fin (m + n)) (ht : t.val < m) : X t = B ⟨t.val, ht⟩ := by simp [X, ht]
  have right (t : Fin (m + n)) (ht : ¬t.val < m) (v : Fin n) :
      v ∈ X t ↔ t.val = m + v.val ∧ ∀ i, v ∉ B i := by simp [X, ht]
  refine ⟨m + n, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    by_cases h : ∃ i, v ∈ B i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i.castAdd n, by rw [left _ i.isLt]; exact hi⟩
    · exact ⟨⟨m + v.val, by omega⟩, (right _ (by simp) _).2 ⟨rfl, not_exists.mp h⟩⟩
  · intro u v huv
    obtain ⟨i, hu, hv⟩ := edge u v huv
    exact ⟨i.castAdd n, by rw [left _ i.isLt]; exact ⟨hu, hv⟩⟩
  · intro v i j k hij hjk hi hk
    by_cases h : k.val < m
    · rw [left _ h] at hk
      rw [left _ (by omega)] at hi ⊢
      exact run v _ _ _ hij hjk hi hk
    obtain ⟨he, hmiss⟩ := (right _ h v).1 hk
    by_cases hi' : i.val < m
    · rw [left _ hi'] at hi
      exact (hmiss _ hi).elim
    have := ((right _ hi' v).1 hi).1
    rwa [show j = i by omega]
  · intro i
    by_cases h : i.val < m
    · rw [left _ h]; apply bound
    refine le_trans (Finset.card_le_one.mpr ?_) (Nat.le_add_left 1 K)
    intro u hu v hv
    have := ((right _ h u).1 hu).1
    have := ((right _ h v).1 hv).1
    omega

/- A passing certificate gives a path decomposition after adding the missing vertices. -/
public theorem feasible_of_bagsOK {n K : ℕ} {es : List (ℕ × ℕ)} {R : List (ℕ × List ℕ)}
    (h : bagsOK es K R = true) : PathwidthChordalGraphsFeasible (n, es, K) := by
  classical
  obtain ⟨hE, hK, hrun⟩ := bagsOK_iff.mp h
  let T := (R.map Prod.fst).toFinset
  let stamp := T.orderIsoOfFin rfl
  have rows (i : Fin T.card) : ∃ b ∈ R, b.1 = (stamp i).val :=
    List.mem_map.mp (List.mem_toFinset.mp (stamp i).property)
  choose row hrow htime using rows
  let B (i : Fin T.card) := Finset.univ.filter fun v : Fin n => v.val ∈ (row i).2
  have mem (v : Fin n) (i : Fin T.card) : v ∈ B i ↔ v.val ∈ (row i).2 := by simp [B]
  have cover (u v : Fin n) (he : (u.val, v.val) ∈ es) : ∃ t, u ∈ B t ∧ v ∈ B t := by
    obtain ⟨b, hb, hu, hv⟩ := hE _ he
    have ht : b.1 ∈ T := List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    obtain ⟨i, hi⟩ := stamp.surjective ⟨b.1, ht⟩
    have heq : (row i).1 = b.1 := (htime i).trans (congrArg Subtype.val hi)
    have sub := hrun b hb _ (hrow i) b hb heq.ge heq.le
    exact ⟨i, (mem u i).2 (sub _ hu hu), (mem v i).2 (sub _ hv hv)⟩
  refine addMissing B ?_ ?_ ?_
  · intro u v huv
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at huv
    rcases huv.2 with he | he
    · exact cover u v he
    · obtain ⟨t, hv, hu⟩ := cover v u he
      exact ⟨t, hu, hv⟩
  · intro v i j k hij hjk hi hk
    apply (mem v j).2
    refine hrun _ (hrow i) _ (hrow j) _ (hrow k) ?_ ?_ _ ((mem v i).1 hi) ((mem v k).1 hk)
    · rw [htime, htime]; exact stamp.monotone hij
    · rw [htime, htime]; exact stamp.monotone hjk
  · intro i
    refine le_trans ?_ ((List.toFinset_card_le _).trans (hK _ (hrow i)))
    exact Finset.card_le_card_of_injOn Fin.val (fun v hv => List.mem_toFinset.2 ((mem v i).1 hv))
      (fun _ _ _ _ h => Fin.ext h)

/-! ### Compressing a decomposition -/

/- Keep one time per edge, rank the selected times and retain only edge endpoints. -/
public theorem exists_bagsOK_of_feasible {n K : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : PathwidthChordalGraphsFeasible (n, es, K)) :
    ∃ R : List (ℕ × List ℕ), bagsOK es K R = true ∧ R.length ≤ es.length ∧
      ∀ b ∈ R, b.1 < es.length ∧ b.2.length ≤ 2 * es.length ∧ ∀ v ∈ b.2, v < n := by
  classical
  obtain ⟨r, X, ⟨-, edge, run⟩, bound⟩ := hf
  let A (t : Fin r) := (X t).map Fin.valEmbedding
  have hit (e : {e // e ∈ es}) : ∃ t, e.val.1 ∈ A t ∧ e.val.2 ∈ A t := by
    obtain ⟨hu, hv, hne⟩ := hes _ e.property
    have adj : (Graph (n, es, K)).Adj ⟨e.val.1, hu⟩ ⟨e.val.2, hv⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl e.property⟩
    obtain ⟨t, h₁, h₂⟩ := edge _ _ adj
    exact ⟨t, Finset.mem_map.mpr ⟨_, h₁, rfl⟩, Finset.mem_map.mpr ⟨_, h₂, rfl⟩⟩
  choose time htime using hit
  let T := (es.attach.map time).toFinset
  let stamp := T.orderIsoOfFin rfl
  let S := (es.map Prod.fst ++ es.map Prod.snd).toFinset
  let row (i : Fin T.card) : ℕ × List ℕ := (i.val, (A (stamp i).val ∩ S).toList)
  have hT : T.card ≤ es.length := (List.toFinset_card_le _).trans (by simp)
  have hS : S.card ≤ 2 * es.length := (List.toFinset_card_le _).trans (by simp [two_mul])
  have mem (i : Fin T.card) (v : ℕ) : v ∈ (row i).2 ↔ v ∈ A (stamp i).val ∧ v ∈ S := by
    simp [row]
  refine ⟨(List.finRange T.card).map row, bagsOK_iff.mpr ⟨?_, ?_, ?_⟩, by simpa using hT, ?_⟩
  · intro e he
    let a : {e // e ∈ es} := ⟨e, he⟩
    have ht : time a ∈ T := List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_attach _ a))
    obtain ⟨i, hi⟩ := stamp.surjective ⟨time a, ht⟩
    refine ⟨row i, List.mem_map_of_mem (List.mem_finRange i), ?_, ?_⟩
    · rw [mem, hi]
      exact ⟨(htime a).1, List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he))⟩
    · rw [mem, hi]
      exact ⟨(htime a).2, List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · rw [List.forall_mem_map]
    intro i _
    simp only [row, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by
      rw [show (A (stamp i).val).card = (X (stamp i).val).card from Finset.card_map _]
      apply bound)
  · simp only [List.forall_mem_map]
    intro i _ j _ k _ hij hjk v hv hw'
    obtain ⟨hu, hs⟩ := (mem i v).mp hv
    obtain ⟨u, hui, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨w, hwk, hwu⟩ := Finset.mem_map.mp ((mem k _).mp hw').1
    have : w = u := Fin.valEmbedding.injective hwu
    subst w
    exact (mem j _).mpr ⟨Finset.mem_map.mpr ⟨u,
      run u _ _ _ (stamp.monotone hij) (stamp.monotone hjk) hui hwk, rfl⟩, hs⟩
  · rw [List.forall_mem_map]
    intro i _
    refine ⟨i.isLt.trans_le hT, ?_, ?_⟩
    · simp only [row, Finset.length_toList]
      exact (Finset.card_le_card Finset.inter_subset_right).trans hS
    · intro v hv
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp ((mem i v).mp hv).1
      exact u.isLt

/-! ### Reading the certificate on raw strings

In each nested loop the first argument is the context and the second is the current frame.
We compare decoded vertex numbers even when their input bit strings are noncanonical. -/

private abbrev Bits := List Bool

private def covered (e b : Bits) : Bool :=
  natMemRaw (afterFrame b) (firstFrame e) && natMemRaw (afterFrame b) (afterFrame e)

/- Drop the stamp and the first vertex (if present), then check that at most `K` frames remain.
This avoids forming a binary successor. -/
private def fits (K b : Bits) : Bool := !frameLt K (afterFrame (afterFrame b))

private def persists (bc v : Bits) : Bool :=
  !natMemRaw (afterFrame bc) v || natMemRaw (firstFrame bc) v

private def triple (ab c : Bits) : Bool :=
  let a := firstFrame ab
  let b := afterFrame ab
  decide (decodeNat (firstFrame b) < decodeNat (firstFrame a)) ||
    decide (decodeNat (firstFrame c) < decodeNat (firstFrame b)) ||
    allF persists (delimit (afterFrame b) ++ afterFrame c) (afterFrame a)

private def fromTwo (Ra b : Bits) : Bool :=
  allF triple (delimit (afterFrame Ra) ++ b) (firstFrame Ra)

private def fromOne (R a : Bits) : Bool := allF fromTwo (delimit R ++ a) R

/- Check the edge list, bound and rows on raw strings, without iterating up to a stamp or bound. -/
public def readBags (E K R : List Bool) : Bool :=
  allF (fun r e => anyF covered e r) R E && allF fits K R && allF fromOne R R

private theorem mem_decode {v xs : Bits} {u : ℕ} {l : List ℕ} (hv : bitDecode v = some u)
    (hl : bitDecode xs = some l) : natMemRaw xs v = decide (u ∈ l) := by
  rw [natMemRaw_eq hl, (Option.some.inj hv : decodeNat v = u), Bool.eq_iff_iff]
  simp

private theorem covered_eq {e b : Bits} {p : ℕ × ℕ} {r : ℕ × List ℕ} (he : bitDecode e = some p)
    (hb : bitDecode b = some r) : covered e b = (decide (p.1 ∈ r.2) && decide (p.2 ∈ r.2)) := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  rw [covered, mem_decode hu (decode_pair_fields hb).2, mem_decode hv (decode_pair_fields hb).2]

private theorem fits_eq {K b : Bits} {k : ℕ} {r : ℕ × List ℕ} (hK : bitDecode K = some k)
    (hb : bitDecode b = some r) : fits K b = decide (r.2.length ≤ k + 1) := by
  have hl := (decode_pair_fields hb).2
  obtain ⟨bs, hf, hm⟩ := Option.bind_eq_some_iff.mp hl
  have hlen := length_eq_of_mapM_eq_some _ hm
  have he := blocks_decode_sound hf
  have ht : afterFrame (afterFrame b) = (bs.tail.map delimit).flatten := by
    rw [he]
    cases bs <;> simp
  rw [Bool.eq_iff_iff]
  simp only [fits, ht, frameLt, undelimitBlocks_flatten_delimit, List.length_tail, hlen,
    Option.some.inj hK, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

private theorem triple_eq {a b c : Bits} {p q r : ℕ × List ℕ} (ha : bitDecode a = some p)
    (hb : bitDecode b = some q) (hc : bitDecode c = some r) :
    triple (delimit a ++ b) c = (decide (q.1 < p.1) || decide (r.1 < q.1) ||
      p.2.all fun v => !decide (v ∈ r.2) || decide (v ∈ q.2)) := by
  obtain ⟨hp, hp'⟩ := decode_pair_fields ha
  obtain ⟨hq, hq'⟩ := decode_pair_fields hb
  obtain ⟨hr, hr'⟩ := decode_pair_fields hc
  simp only [triple, firstFrame_delimit, afterFrame_delimit, Option.some.inj hp,
    Option.some.inj hq, Option.some.inj hr]
  congr 1
  refine allF_decode hp' fun v u hu => ?_
  simp only [persists, firstFrame_delimit, afterFrame_delimit, mem_decode hu hr', mem_decode hu hq']

/- On decoded inputs the frame check agrees with the list check. -/
public theorem readBags_eq {E K R : List Bool} {es : List (ℕ × ℕ)} {k : ℕ}
    {rs : List (ℕ × List ℕ)} (he : bitDecode E = some es) (hk : bitDecode K = some k)
    (hr : bitDecode R = some rs) : readBags E K R = bagsOK es k rs := by
  unfold readBags bagsOK
  congr 1
  · congr 1
    · refine allF_decode he fun e p hp => ?_
      exact anyF_decode hr fun b q hq => covered_eq hp hq
    · exact allF_decode hr fun b q hq => fits_eq hk hq
  · refine allF_decode hr fun a p hp => ?_
    unfold fromOne
    refine allF_decode hr fun b q hq => ?_
    simp only [fromTwo, firstFrame_delimit, afterFrame_delimit]
    exact allF_decode hr fun c r hr' => triple_eq hp hq hr'

/-! ### Polynomial time on all inputs -/

/- The raw check is polynomial-time even on malformed inputs. -/
public theorem polyReadBags {E K R : List Bool → List Bool} (he : IsPolyTime E)
    (hk : IsPolyTime K) (hr : IsPolyTime R) : IsPolyTime fun s => readBags (E s) (K s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hcov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatMemRaw (A.comp A) (F.comp F)) (polyNatMemRaw (A.comp A) (F.comp A))
  have hfit : IsPolyTime fun s => fits (firstFrame s) (afterFrame s) :=
    polyNotB (polyFrameLt F ((A.comp A).comp A))
  have hper : IsPolyTime fun s => persists (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatMemRaw (F.comp A) A)) (polyNatMemRaw (F.comp F) A)
  have htri : IsPolyTime fun s => triple (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or
      (polyNatLt ((F.comp A).comp F) ((F.comp F).comp F))
      (polyNatLt (A.comp F) ((F.comp A).comp F)))
      (polyAllF hper (polyPack ((F.comp A).comp A) (A.comp A)) ((F.comp F).comp A))
  have htwo : IsPolyTime fun s => fromTwo (firstFrame s) (afterFrame s) :=
    polyAllF htri (polyPack (F.comp A) A) (F.comp F)
  have hone : IsPolyTime fun s => fromOne (firstFrame s) (afterFrame s) :=
    polyAllF htwo (polyPack F A) F
  have hedge : IsPolyTime fun s => anyF covered (afterFrame s) (firstFrame s) :=
    polyAnyF hcov A F
  exact combine Bool.and (combine Bool.and
    (polyAllF (P := fun r e => anyF covered e r) hedge hr he) (polyAllF hfit hk hr))
    (polyAllF hone hr hr)

end MetaMathlibExt.Complexity.NPComplete.PathwidthBagCertificates
