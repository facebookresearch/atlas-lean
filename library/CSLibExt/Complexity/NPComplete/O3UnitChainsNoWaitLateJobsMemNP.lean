/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# No-wait three-machine unit open shop with chains: membership in NP

The verifier decides `Valid` on the decoded instance and a list of rows, one per due date.
Each row gives the job start, the three machine times and a bit marking lateness. Pairwise
comparisons rule out machine collisions. The chain arcs must have distinct sources and distinct
targets, and strictly increasing starts along arcs exclude cycles.

For a yes-instance with `n` jobs, replacing times by their ranks among occupied slots preserves
strict comparisons between operations and cannot widen a job's time window. The resulting
schedule gives an accepted certificate with each time at most `3n`, costing at most `84n + 17`
bits per job including framing and the mark. The number of jobs is at most the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Removing idle slots -/

private theorem compress {i : F3UnitChainsLateJobsInstance}
    (h : O3UnitChainsNoWaitLateJobsFeasible i) :
    ∃ (S : Fin i.1.length → ℕ) (σ : Fin 3 → Fin i.1.length → ℕ),
      IsNoWaitSchedule 3 i.1.length i.2.1 S σ ∧
      (Finset.univ.filter fun j => i.1.get j < S j + 3).card ≤ i.2.2 ∧
      (∀ j, S j ≤ 3 * i.1.length) ∧ ∀ k j, σ k j ≤ 3 * i.1.length := by
  obtain ⟨S, σ, ⟨⟨hm, hj, ha⟩, hw⟩, hl⟩ := h
  let T := Finset.univ.image (fun p : Fin 3 × Fin i.1.length => σ p.1 p.2)
  let rank (t : ℕ) := (T.filter (· < t)).card
  have bound (t) : rank t ≤ 3 * i.1.length := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp
  have le (t) : rank t ≤ t := by
    simpa using (Finset.card_le_card (s := T.filter (· < t)) (t := Finset.range t)
      (fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2))
  have mono : Monotone rank := fun _ _ hab => Finset.card_le_card fun _ hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_le hab⟩
  have step (t) : rank (t + 1) ≤ rank t + 1 := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le t (T.filter (· < t)))
    intro a ha
    obtain ⟨hat, hlt⟩ := Finset.mem_filter.mp ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hat, h⟩)
    · exact Finset.mem_insert.mpr (.inl h)
  have strict {k j t} (h : σ k j < t) : rank (σ k j) < rank t := by
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans h⟩
    · have mem : σ k j ∈ T := Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem, h⟩))).2
  have inj {k j l a} (e : rank (σ k j) = rank (σ l a)) : σ k j = σ l a :=
    le_antisymm (le_of_not_gt fun h => (strict h).ne e.symm)
      (le_of_not_gt fun h => (strict h).ne e)
  refine ⟨rank ∘ S, fun k => rank ∘ σ k, ⟨⟨fun k _ _ e => hm k (inj e),
    fun j _ _ e => hj j (inj e), fun a b hab k l => strict (ha a b hab k l)⟩, ?_⟩,
    le_trans (Finset.card_le_card ?_) hl, fun _ => bound _, fun _ _ => bound _⟩
  · intro k j
    obtain ⟨lo, hi⟩ := hw k j
    refine ⟨mono lo, lt_of_le_of_lt (mono (Nat.le_of_lt_succ hi)) ?_⟩
    dsimp only [Function.comp_apply]
    have := step (S j)
    have hstep : rank (S j + 2) ≤ rank (S j + 1) + 1 := step (S j + 1)
    omega
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans_le
      (Nat.add_le_add_right (le _) 3)⟩

/-! ### The verifier -/

private abbrev Row := (ℕ × ℕ × ℕ × ℕ) × Bool

private def slot (r : Row) : Fin 3 → ℕ
  | 0 => r.1.2.1
  | 1 => r.1.2.2.1
  | 2 => r.1.2.2.2

private def within (s t : ℕ) : Bool := !decide (t < s) && decide (t < s + 3)

private def rowOK (d : ℕ) (r : Row) : Bool :=
  let (s, a, b, c) := r.1
  within s a && within s b && within s c &&
    !decide (a = b) && !decide (a = c) && !decide (b = c) && (r.2 == decide (d < s + 3))

private def separate (r t : Row) : Bool :=
  !decide (r.1.2.1 = t.1.2.1) && !decide (r.1.2.2.1 = t.1.2.2.1) &&
    !decide (r.1.2.2.2 = t.1.2.2.2)

private abbrev Valid (i : F3UnitChainsLateJobsInstance) (rs : List Row) : Prop :=
  i.1.length = rs.length ∧
  (∀ p ∈ i.1.zip rs, rowOK p.1 p.2 = true) ∧
  (rs.Pairwise fun r t => separate r t = true) ∧
  (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map Prod.snd).Nodup ∧
  (∀ a ∈ i.2.1, a.1 < rs.length ∧ a.2 < rs.length ∧
    (rs.getD a.1 default).1.1 + 3 ≤ (rs.getD a.2 default).1.1) ∧
  rs.countP Prod.snd ≤ i.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyValid : PolyRaw (fun z : F3UnitChainsLateJobsInstance × List Row =>
    decide (Valid z.1 z.2)) := by
  have hsep : PolyRaw (fun z : F3UnitChainsLateJobsInstance × List Row =>
      decide (z.2.Pairwise fun r t => separate r t = true)) := by
    apply PolyRaw.listPairwise (R := fun _ => separate) PolyRaw.snd
    simp only [separate]
    fun_prop
  simp only [Valid, Bool.decide_and, List.decide_forall_mem, ← List.dedup_eq_self,
    List.countP_eq_length_filter, rowOK, within, beq_eq_decide, Bool.decide_coe]
  fun_prop

/-! ### Correctness on decoded data -/

private theorem rowOK_iff (d : ℕ) (r : Row) : rowOK d r = true ↔
    Function.Injective (slot r) ∧ (∀ k, r.1.1 ≤ slot r k ∧ slot r k < r.1.1 + 3) ∧
    r.2 = decide (d < r.1.1 + 3) := by
  simp only [rowOK, within, Bool.and_eq_true, ← decide_not, decide_eq_true_eq, not_lt,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, ab⟩, ac⟩, bc⟩, l⟩
    refine ⟨?_, ?_, l⟩
    · intro k j h
      fin_cases k <;> fin_cases j <;> simp only [slot] at h <;> solve | rfl | grind
    · intro k
      fin_cases k
      · exact a
      · exact b
      · exact c
  · rintro ⟨hinj, hw, hl⟩
    exact ⟨⟨⟨⟨⟨⟨hw 0, hw 1⟩, hw 2⟩, hinj.ne (by decide : (0 : Fin 3) ≠ 1)⟩,
      hinj.ne (by decide : (0 : Fin 3) ≠ 2)⟩, hinj.ne (by decide : (1 : Fin 3) ≠ 2)⟩, hl⟩

private theorem separate_iff (r t : Row) : separate r t = true ↔ ∀ k, slot r k ≠ slot t k := by
  simp only [separate, Bool.and_eq_true, ← decide_not, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2⟩

private theorem sound {i : F3UnitChainsLateJobsInstance} {rs : List Row} (hv : Valid i rs) :
    WellFormed i ∧ O3UnitChainsNoWaitLateJobsFeasible i := by
  obtain ⟨hlen, rows, sep, src, tgt, arcs, late⟩ := hv
  let f (j : ℕ) := (rs.getD j default).1.1
  have acyclic {a b} (h : Relation.TransGen (fun x y => (x, y) ∈ i.2.1) a b) : f a < f b := by
    have edge {x y} (he : (x, y) ∈ i.2.1) : f x < f y :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (arcs _ he).2.2
    induction h with
    | single h => exact edge h
    | tail _ h ih => exact ih.trans (edge h)
  have nodup := List.Nodup.of_map Prod.fst src
  refine ⟨⟨nodup, fun a ha => ?_, (List.nodup_map_iff_inj_on nodup).mp src,
    (List.nodup_map_iff_inj_on nodup).mp tgt, fun j h => lt_irrefl _ (acyclic h)⟩, ?_⟩
  · rw [hlen]
    exact ⟨(arcs a ha).1, (arcs a ha).2.1⟩
  let r (j : Fin i.1.length) := rs.getD j.val default
  have row (j : Fin i.1.length) : rowOK (i.1.get j) (r j) = true := by
    have hz : j.val < (i.1.zip rs).length := by simp [← hlen]
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    dsimp only [r]
    rw [List.getD_eq_getElem _ _ (show j.val < rs.length by rw [← hlen]; exact j.isLt)]
    exact rows _ hm
  have ok (j) := (rowOK_iff _ _).mp (row j)
  have eq : rs = List.ofFn r := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hj'
    simp only [List.getElem_ofFn, r, List.getD_eq_getElem _ _ hj]
  rw [eq, List.pairwise_ofFn] at sep
  rw [eq, List.countP_ofFn] at late
  refine ⟨fun j => (r j).1.1, fun k j => slot (r j) k, ⟨⟨?_, fun j => (ok j).1, ?_⟩,
    fun k j => (ok j).2.1 k⟩, ?_⟩
  · intro k a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((separate_iff _ _ |>.mp (sep hab)) k h).elim
    · exact hab
    · exact ((separate_iff _ _ |>.mp (sep hab)) k h.symm).elim
  · intro a b hab k l
    exact (ok a).2.1 k |>.2.trans_le ((arcs (a.val, b.val) hab).2.2.trans ((ok b).2.1 l).1)
  · simpa only [fun j => (ok j).2.2, decide_eq_true_eq] using late

-- Each end of a three-slot window is attained, since the three times are distinct.
private theorem extremes (s : ℕ) (t : Fin 3 → ℕ) (h : Function.Injective t)
    (w : ∀ k, s ≤ t k ∧ t k < s + 3) : (∃ k, t k = s) ∧ (∃ k, t k = s + 2) := by
  have a := w 0
  have b := w 1
  have c := w 2
  have ab := h.ne (by decide : (0 : Fin 3) ≠ 1)
  have ac := h.ne (by decide : (0 : Fin 3) ≠ 2)
  have bc := h.ne (by decide : (1 : Fin 3) ≠ 2)
  have hit (x : ℕ) (hx : s ≤ x ∧ x < s + 3) : ∃ k, t k = x := by
    by_contra! hn
    have := hn 0
    have := hn 1
    have := hn 2
    omega
  exact ⟨hit s (by omega), hit (s + 2) (by omega)⟩

private def entry (d s : ℕ) (t : Fin 3 → ℕ) : Row :=
  ((s, t 0, t 1, t 2), decide (d < s + 3))

private theorem slot_entry (d s : ℕ) (t : Fin 3 → ℕ) : slot (entry d s t) = t := by
  funext k
  fin_cases k <;> rfl

private theorem complete {i : F3UnitChainsLateJobsInstance} (hw : WellFormed i)
    {S : Fin i.1.length → ℕ} {σ : Fin 3 → Fin i.1.length → ℕ}
    (hs : IsNoWaitSchedule 3 i.1.length i.2.1 S σ)
    (hl : (Finset.univ.filter fun j => i.1.get j < S j + 3).card ≤ i.2.2) :
    Valid i (List.ofFn fun j => entry (i.1.get j) (S j) (fun k => σ k j)) := by
  obtain ⟨⟨hm, hj, ha⟩, win⟩ := hs
  obtain ⟨hn, bounds, src, tgt, -⟩ := hw
  refine ⟨by simp, ?_, List.pairwise_ofFn.mpr ?_, hn.map_on src, hn.map_on tgt, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, List.getElem_ofFn, rowOK_iff, slot_entry]
    exact ⟨hj _, fun k => win k _, rfl⟩
  · intro a b hab
    rw [separate_iff, slot_entry, slot_entry]
    exact fun k => (hm k).ne hab.ne
  · rintro ⟨a, b⟩ hab
    obtain ⟨h₁, h₂⟩ := bounds _ hab
    let x : Fin i.1.length := ⟨a, h₁⟩
    let y : Fin i.1.length := ⟨b, h₂⟩
    obtain ⟨k, hk⟩ := (extremes _ _ (hj x) (fun k => win k x)).2
    obtain ⟨l, hl⟩ := (extremes _ _ (hj y) (fun k => win k y)).1
    have h := ha x y hab k l
    rw [hk, hl] at h
    simp only [List.length_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, h₁, h₂,
      dite_eq_left, Option.getD_some, entry, true_and]
    exact h
  · simpa only [List.countP_ofFn, entry, decide_eq_true_eq] using hl

/-! ### Certificate size and membership -/

private theorem short {n : ℕ} (d S : Fin n → ℕ) (σ : Fin 3 → Fin n → ℕ)
    (hs : ∀ j, S j ≤ 3 * n) (ht : ∀ k j, σ k j ≤ 3 * n) :
    (bitEncode (List.ofFn fun j => entry (d j) (S j) (fun k => σ k j))).length ≤
      n * (84 * n + 17) := by
  have small {a : ℕ} (h : a ≤ 3 * n) : (bitEncode a).length ≤ 3 * n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_two_pow_self))
  refine (PolyRaw.length_encode_list_le _ (42 * n + 8) ?_).trans ?_
  · rw [List.forall_mem_ofFn_iff]
    intro j
    simp only [entry, PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_cons,
      List.length_nil]
    have := small (hs j)
    have := small (ht 0 j)
    have := small (ht 1 j)
    have := small (ht 2 j)
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitLateJobs_mem_NP :
    o3UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ O3UnitChainsNoWaitLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat hc))
      polyCanonical_bool))
    (polyDecodable_list (polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hd))
      polyDecodable_bool))
    ?_ polyValid (fun _ _ hv => sound (of_decide_eq_true hv))
    (Polynomial.X * (Polynomial.C 84 * Polynomial.X + Polynomial.C 17)) ?_
  · intro x
    cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [o3UnitChainsNoWaitLateJobsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨S, σ, hs, hl, sb, tb⟩ := compress hf
    refine ⟨_, decide_eq_true (complete hw hs hl), ?_⟩
    have le := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    exact (short i.1.get S σ sb tb).trans (Nat.mul_le_mul le (by omega))

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs
