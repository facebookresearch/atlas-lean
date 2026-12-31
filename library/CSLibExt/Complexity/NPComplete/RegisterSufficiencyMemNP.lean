/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.NodupEquivFin

/-!
# REGISTER SUFFICIENCY belongs to NP

The binary vertex count can be exponentially larger than the input, so a certificate need not name
every vertex. It is a list, in the order of computation, that contains all arc endpoints. For each
listed vertex the verifier counts the registers in use after its computation: the vertex itself, and
the earlier values that are outputs or operands of a later vertex. The vertices missing from the
list are isolated and can be computed last. In this last phase only outputs are held, so the
verifier also checks that at most `K` vertices are outputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The verifier -/

-- After `r` is computed, `s` is held if it is `r`, or if it comes before `r` in `L` and is an
-- output or an operand of a vertex after `r`.
private def held (E : List (ℕ × ℕ)) (L : List ℕ) (r s : ℕ) : Bool :=
  decide (s = r) || decide (L.idxOf s < L.idxOf r) && ((E.all fun e => !decide (e.2 = s)) ||
    E.any fun e => decide (e.2 = s) && decide (L.idxOf r < L.idxOf e.1))

-- The certificate `z.2` lists vertices in the order of their computation. It must contain both ends
-- of every arc, the operand first. Repeated entries and entries that are not vertices need no
-- check: they can only add to the counts.
private def check (z : RegisterSufficiencyInstance × List ℕ) : Bool :=
  decide (0 < z.1.2.2) && decide (z.1.2.1.dedup = z.1.2.1) &&
    decide (z.1.1 ≤ z.1.2.2 + (z.1.2.1.map fun e => e.2).dedup.length) &&
    (z.1.2.1.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && decide (e.1 ∈ z.2) &&
      decide (z.2.idxOf e.2 < z.2.idxOf e.1)) &&
    z.2.all fun r => decide ((z.2.filter (held z.1.2.1 z.2 r)).length ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check held
  fun_prop

private theorem held_iff {E : List (ℕ × ℕ)} {L : List ℕ} {r s : ℕ} :
    held E L r s = true ↔ s = r ∨ L.idxOf s < L.idxOf r ∧
      ((∀ e ∈ E, e.2 ≠ s) ∨ ∃ e ∈ E, e.2 = s ∧ L.idxOf r < L.idxOf e.1) := by
  simp [held]

private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} :
    check ((n, E, K), L) = true ↔ 0 < K ∧ E.Nodup ∧ n ≤ K + (E.map Prod.snd).toFinset.card ∧
      (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ∈ L ∧ L.idxOf e.2 < L.idxOf e.1) ∧
        ∀ r ∈ L, (L.filter (held E L r)).length ≤ K := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    List.card_toFinset, and_assoc]

/-! ### Soundness -/

variable {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ}

-- An instance with an accepted certificate is a yes-instance.
private theorem sound (h : check ((n, E, K), L) = true) :
    WellFormed (n, E, K) ∧ RegisterSufficiencyFeasible (n, E, K) := by
  classical
  obtain ⟨hK, hnd, hout, hE, hreg⟩ := check_iff.mp h
  -- Compute the listed vertices in the order of the list, then all others.
  let f (u : Fin n) := if u.val ∈ L then L.idxOf u.val else L.length + u.val
  have hf₁ {u : Fin n} (hu : u.val ∈ L) : f u = L.idxOf u.val := by simp [f, hu]
  have hf₂ {u : Fin n} (hu : u.val ∉ L) : f u = L.length + u.val := by simp [f, hu]
  have hlt {u : Fin n} (hu : u.val ∈ L) : f u < L.length :=
    hf₁ hu ▸ List.idxOf_lt_length_of_mem hu
  have hf : Function.Injective f := by
    intro u v e
    by_cases hu : u.val ∈ L <;> by_cases hv : v.val ∈ L
    · rw [hf₁ hu, hf₁ hv] at e
      exact Fin.ext ((List.idxOf_inj hu).mp e)
    · have := hlt hu
      rw [hf₂ hv] at e
      omega
    · have := hlt hv
      rw [hf₂ hu] at e
      omega
    · rw [hf₂ hu, hf₂ hv] at e
      exact Fin.ext (by omega)
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin n), ∀ u v, (p u).val < (p v).val ↔ f u < f v := by
    have hs := (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
    exact ⟨(Tuple.sort f).symm, fun u v => by simpa using (hs.lt_iff_lt (a := (Tuple.sort f).symm u)
      (b := (Tuple.sort f).symm v)).symm⟩
  have order (u v : Fin n) (a : (u.val, v.val) ∈ E) : (p v).val < (p u).val := by
    obtain ⟨-, -, hu, ha⟩ := hE _ a
    have hv : v.val ∈ L := List.idxOf_lt_length_iff.mp (ha.trans (List.idxOf_lt_length_of_mem hu))
    rw [hp, hf₁ hu, hf₁ hv]
    exact ha
  have acyclic (u v : Fin n) (path : Relation.TransGen (Graph (n, E, K)).Adj u v) :
      (p v).val < (p u).val := by
    induction path with
    | single a => exact order _ _ a
    | tail _ a ih => exact (order _ _ a).trans ih
  refine ⟨⟨hnd, fun e he => ⟨(hE e he).1, (hE e he).2.1⟩, fun u a => lt_irrefl _ (acyclic u u a),
    hK⟩, p.symm, fun k => Finset.univ.filter fun u => (p u).val < k.val ∧
      ((p u).val + 1 = k.val ∨ (∀ e ∈ E, e.2 ≠ u.val) ∨
        ∃ w : Fin n, k.val ≤ (p w).val ∧ (w.val, u.val) ∈ E), ?_, by simp, ?_, ?_⟩
  · refine Fin.cases (by simp) fun k => ?_
    obtain ⟨v, rfl⟩ := p.surjective k
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    by_cases hv : v.val ∈ L
    · refine ((Finset.card_le_card fun x hx => ?_).trans (List.toFinset_card_le _)).trans
        (hreg v hv)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hle, hu⟩ := (Finset.mem_filter.mp hu).2
      rw [Fin.val_succ] at hle hu
      rcases eq_or_ne u v with rfl | hne
      · simp [hv, held_iff]
      have huv : f u < f v := (hp u v).mp (by have := Fin.val_ne_of_ne (p.injective.ne hne); omega)
      have hL : u.val ∈ L := by
        by_contra hn
        have := hlt hv
        rw [hf₂ hn] at huv
        omega
      rw [hf₁ hL, hf₁ hv] at huv
      refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hL, held_iff.mpr (.inr ⟨huv, ?_⟩)⟩)
      rcases hu with hu | hu | ⟨w, hw, a⟩
      · exact absurd (p.injective (Fin.ext (by omega))) hne
      · exact .inl hu
      · refine .inr ⟨_, a, rfl, ?_⟩
        have := (hp v w).mp (by omega)
        rwa [hf₁ hv, hf₁ (hE _ a).2.2.1] at this
    · have sub : (E.map Prod.snd).toFinset ⊆ Finset.range n := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact Finset.mem_range.mpr (hE e he).2.1
      refine (Finset.card_le_card (t := Finset.range n \ (E.map Prod.snd).toFinset)
        fun x hx => ?_).trans (by
          rw [Finset.card_sdiff_of_subset sub, Finset.card_range]
          exact Nat.sub_le_of_le_add hout)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hle, hu⟩ := (Finset.mem_filter.mp hu).2
      rw [Fin.val_succ] at hle hu
      have last (w : Fin n) (hw : w.val ∈ L) : (p w).val < (p v).val :=
        (hp w v).mpr ((hlt hw).trans_le (by rw [hf₂ hv]; omega))
      simp only [Finset.mem_sdiff, Finset.mem_range, u.isLt, List.mem_toFinset, List.mem_map,
        true_and, not_exists, not_and]
      rcases hu with hu | hu | ⟨w, hw, a⟩
      · obtain rfl : u = v := p.injective (Fin.ext (by omega))
        intro e he eq
        have h := (hE e he).2.2
        exact hv (eq ▸ List.idxOf_lt_length_iff.mp (h.2.trans (List.idxOf_lt_length_of_mem h.1)))
      · exact hu
      · have := last w (hE _ a).2.2.1
        omega
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p u).isLt, .inr (.inl fun e he eq => ?_)⟩
    exact hu ⟨e.1, (hE e he).1⟩ (show (e.1, u.val) ∈ E from eq ▸ he)
  · intro k
    obtain ⟨v, rfl⟩ := p.surjective k
    simp only [Equiv.symm_apply_apply, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc]
    refine ⟨by simp, ?_, fun u a => ⟨order _ _ a, .inr (.inr ⟨v, le_rfl, a⟩)⟩⟩
    rintro u ⟨⟨hle, hu⟩, hne⟩
    have := Fin.val_ne_of_ne (p.injective.ne hne)
    refine ⟨by omega, ?_⟩
    rcases hu with hu | hu | ⟨w, hw, a⟩
    · omega
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨w, by omega, a⟩)

/-! ### Completeness -/

-- Suppose that no value is held at the start and that step `k` adds at most the value `v k` that it
-- computes. Then a value held at cut `j` was computed before `j`, and it is held at every cut from
-- its computation up to `j`.
private theorem retained {v : Equiv.Perm (Fin n)} {S : Fin (n + 1) → Finset (Fin n)}
    (empty : S 0 = ∅) (step : ∀ k : Fin n, S k.succ \ {v k} ⊆ S k.castSucc) {b : Fin n}
    {j : Fin (n + 1)} (hb : v b ∈ S j) :
    b.val < j.val ∧ ∀ i : Fin (n + 1), b.val < i.val → i ≤ j → v b ∈ S i := by
  induction j using Fin.induction with
  | zero => simp [empty] at hb
  | succ j ih =>
    have last (i : Fin (n + 1)) (h : i.val = j.val + 1) : v b ∈ S i :=
      (show i = j.succ from Fin.ext h) ▸ hb
    rcases eq_or_ne b j with rfl | hne
    · exact ⟨Nat.lt_succ_self _, fun i h₁ h₂ => last i (le_antisymm h₂ h₁)⟩
    · obtain ⟨h₁, h₂⟩ := ih (step j (Finset.mem_sdiff.mpr ⟨hb, by simpa using hne⟩))
      refine ⟨h₁.trans (Nat.lt_succ_self _), fun i hi hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (show i.val ≤ j.val + 1 from hj) with h | h
      · exact h₂ i hi (Nat.le_of_lt_succ h)
      · exact last i h

-- A yes-instance has an accepted certificate, the arc endpoints in the order of their computation,
-- whose encoding is at most quadratically long in that of the instance.
private theorem complete (hw : WellFormed (n, E, K)) (hf : RegisterSufficiencyFeasible (n, E, K)) :
    ∃ L : List ℕ, check ((n, E, K), L) = true ∧
      (bitEncode L).length ≤ (bitEncode ((n, E, K) : RegisterSufficiencyInstance)).length ^ 2 := by
  classical
  obtain ⟨hnd, hE, -, hK⟩ := hw
  obtain ⟨v, S, size, empty, final, step⟩ := hf
  have keep {b : Fin n} {j : Fin (n + 1)} := retained (b := b) (j := j) empty fun k => (step k).2.1
  -- List the arc endpoints in the order of their computation.
  let T := (Finset.univ.filter fun k => (v k).val ∈ E.map Prod.fst ++ E.map Prod.snd).sort
  let g (k : Fin n) := (v k).val
  have hg : Function.Injective g := Fin.val_injective.comp v.injective
  have hT {k : Fin n} : k ∈ T ↔ g k ∈ E.map Prod.fst ++ E.map Prod.snd := by simp [T, g]
  have hs : T.SortedLT := Finset.sortedLT_sort _
  have pos (l : List (Fin n)) (a : Fin n) : (l.map g).idxOf (g a) = l.idxOf a := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.idxOf_cons, hg.eq_iff, ih]
  have idx {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) :
      (T.map g).idxOf (g a) < (T.map g).idxOf (g b) ↔ a < b := by
    rw [pos, pos]
    exact (hs.getIso T).symm.lt_iff_lt (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
  have arc (e : ℕ × ℕ) (he : e ∈ E) :
      ∃ a ∈ T, ∃ b ∈ T, e = (g a, g b) ∧ v b ∈ S a.castSucc := by
    obtain ⟨a, ha⟩ := v.surjective ⟨e.1, (hE e he).1⟩
    obtain ⟨b, hb⟩ := v.surjective ⟨e.2, (hE e he).2⟩
    have eq : e = (g a, g b) := by simp [g, ha, hb]
    rw [eq] at he
    exact ⟨a, hT.mpr (List.mem_append_left _ (List.mem_map_of_mem he)), b,
      hT.mpr (List.mem_append_right _ (List.mem_map_of_mem he)), eq, (step a).2.2 _ he⟩
  refine ⟨T.map g, check_iff.mpr ⟨hK, hnd, ?_, fun e he => ?_, fun r hr => ?_⟩, ?_⟩
  · have sub : Finset.range n \ (E.map Prod.snd).toFinset ⊆ (S (Fin.last n)).image Fin.val := by
      intro x hx
      obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_range.mp hx⟩, final _ fun w a =>
        hn (List.mem_toFinset.mpr (List.mem_map_of_mem a)), rfl⟩
    have h₁ : _ ≤ K := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (size _))
    have h₂ := Finset.le_card_sdiff (E.map Prod.snd).toFinset (Finset.range n)
    rw [Finset.card_range] at h₂
    omega
  · obtain ⟨a, ha, b, hb, rfl, h⟩ := arc e he
    exact ⟨(v a).isLt, (v b).isLt, List.mem_map_of_mem ha, (idx hb ha).mpr (keep h).1⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    rw [← List.toFinset_card_of_nodup ((hs.nodup.map hg).filter _)]
    refine (Finset.card_le_card (t := (S a.succ).image Fin.val) fun s hx => ?_).trans
      (Finset.card_image_le.trans (size _))
    obtain ⟨hm, hh⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    refine Finset.mem_image.mpr ⟨v b, ?_, rfl⟩
    rcases held_iff.mp hh with eq | ⟨lt, h⟩
    · rw [hg eq]
      exact (step a).1
    have lt : b.val < a.succ.val := Nat.lt_succ_of_lt ((idx hb ha).mp lt)
    rcases h with h | ⟨e, he, eq, hr⟩
    · exact (keep (final _ fun w hw => h _ hw rfl)).2 _ lt (Fin.le_last _)
    · obtain ⟨c, hc, d, -, rfl, hd⟩ := arc e he
      obtain rfl := hg eq
      exact (keep hd).2 _ lt ((idx ha hc).mp hr)
  · have len : (T.map g).length ≤ 2 * E.length := by
      refine (List.subperm_of_subset (hs.nodup.map hg) fun x hx => ?_).length_le.trans
        (by simp [two_mul] : (E.map Prod.fst ++ E.map Prod.snd).length ≤ _)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hT.mp ha
    have h₁ : (bitEncode (T.map g)).length ≤ _ := length_bitEncode_list_le (m := n.size)
      fun x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        rw [BinaryNatEncoding.length_bitEncode]
        exact Nat.size_le_size (v a).isLt.le
    have h₂ := length_le_length_bitEncode E
    refine h₁.trans ((Nat.mul_le_mul ?_ ?_).trans_eq (pow_two _).symm) <;>
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] <;> omega

/-! ### Membership on arbitrary bit strings -/

/-- **REGISTER SUFFICIENCY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem registerSufficiency_mem_NP :
    registerSufficiencyDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RegisterSufficiencyFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.X ^ 2) fun i hi => ?_
  · cases hx : bitDecode (α := RegisterSufficiencyInstance) x <;> simp [registerSufficiencyDec, hx]
  · simpa using complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency
