/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DIRECTED RURAL POSTMAN belongs to NP

A certificate is a walk, given as the list of the indices of its arcs. The verifier checks on the
decoded instance and walk that the instance is well formed and that the walk qualifies: the
indices name arcs, each arc of the walk ends where the next one starts and the last one where the
first one starts, every required pair is the pair of an arc of the walk, and the lengths of the
arcs, each counted at every traversal, sum to at most the bound.

* `exists_short_qualifies`: a qualifying walk can be shortened to one with at most `|A| (k + 1)`
  arcs, where `|A|` is the number of arcs and `k` the number of distinct required pairs. If some
  arc occurs at least `k + 2` times, the walk has two occurrences of it with a stretch between them
  whose required pairs are all traversed outside the stretch and the second occurrence
  (`exists_cut`); removing the stretch and the second occurrence keeps the walk closed and covering
  and does not increase its total length, as arc lengths are natural numbers (`qualifies_cut`).
* `polyCheck`: the check of a decoded instance and walk is raw polynomial-time.
* `directedRuralPostman_mem_NP`: DIRECTED RURAL POSTMAN belongs to NP. A yes-instance whose
  canonical encoding has `N` bits has an accepted certificate, a walk with at most `|A| (k + 1)`
  arcs, whose encoding has at most `N (N + 1) (2 N + 1)` bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Short qualifying walks -/

-- If `j` occurs at least `m + 2` times in `w` and `S` has at most `m` elements, then `w` has two
-- occurrences of `j` with a stretch `b` between them whose labels `π x` in `S` all also occur
-- outside `b` and the second occurrence: every stretch between consecutive occurrences that is not
-- of this kind holds a label of `S` found nowhere else, and these labels are distinct.
private theorem exists_cut (π : ℕ → ℕ × ℕ) (j : ℕ) :
    ∀ (m : ℕ) (S : Finset (ℕ × ℕ)) (w : List ℕ), S.card ≤ m → m + 2 ≤ w.count j →
      ∃ a b c, w = a ++ j :: (b ++ j :: c) ∧
        ∀ r ∈ S, (∃ x ∈ b, π x = r) → ∃ x ∈ a ++ j :: c, π x = r
  | m, S, w, hS, hc => by
    obtain ⟨a₀, t, rfl, ha₀⟩ :=
      List.eq_append_cons_of_mem (a := j) (xs := w) (List.count_pos_iff.mp (by omega))
    have hct : m + 1 ≤ t.count j := by
      simp only [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem ha₀]
        at hc
      omega
    obtain ⟨b₁, r, rfl, hb₁⟩ :=
      List.eq_append_cons_of_mem (a := j) (xs := t) (List.count_pos_iff.mp (by omega))
    by_cases hgood : ∀ q ∈ S, (∃ x ∈ b₁, π x = q) → ∃ x ∈ a₀ ++ j :: r, π x = q
    · exact ⟨a₀, b₁, r, rfl, hgood⟩
    · push Not at hgood
      obtain ⟨p, hpS, hpb, hpn⟩ := hgood
      cases m with
      | zero =>
        rw [Nat.le_zero, Finset.card_eq_zero] at hS
        simp [hS] at hpS
      | succ m =>
        have hcr : m + 2 ≤ (j :: r).count j := by
          simp only [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hb₁]
            at hct
          simp only [List.count_cons_self]
          omega
        obtain ⟨a', b', c', he, hv⟩ := exists_cut π j m (S.erase p) (j :: r)
          (by rw [Finset.card_erase_of_mem hpS]; omega) hcr
        refine ⟨a₀ ++ j :: (b₁ ++ a'), b', c', by rw [he]; simp, fun q hq hqb => ?_⟩
        have hqp : q ≠ p := by
          rintro rfl
          obtain ⟨x, hx, hxq⟩ := hqb
          refine hpn x ?_ hxq
          have : x ∈ j :: r := by rw [he]; simp [hx]
          simp only [List.mem_append, List.mem_cons] at this ⊢
          tauto
        obtain ⟨x, hx, hxq⟩ := hv q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hqb
        refine ⟨x, ?_, hxq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        tauto

-- A list of numbers below `L`, none occurring more than `K` times, has at most `L * K` entries.
private theorem length_le_of_count_le {w : List ℕ} {L K : ℕ} (hlt : ∀ x ∈ w, x < L)
    (hc : ∀ x, w.count x ≤ K) : w.length ≤ L * K := by
  classical
  calc w.length = ∑ x ∈ w.toFinset, w.count x := (List.sum_toFinset_count_eq_length w).symm
    _ ≤ ∑ x ∈ Finset.range L, w.count x :=
      Finset.sum_le_sum_of_subset fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    _ ≤ ∑ _x ∈ Finset.range L, K := Finset.sum_le_sum fun x _ => hc x
    _ = L * K := by simp

/-- A qualifying walk of an instance: a list of arc indices, each below the number of arcs, each
arc ending where the next starts and the last ending where the first starts, traversing every
required arc, with total length at most the bound; the walk of `DirectedRuralPostmanFeasible`. -/
private def Qualifies (i : DirectedRuralPostmanInstance) (walk : List ℕ) : Prop :=
  (∀ j ∈ walk, j < i.2.1.length) ∧
    walk.IsChain (fun j k => (arc i j).2.1 = (arc i k).1) ∧
    walk.getLast?.map (fun j => (arc i j).2.1) = walk.head?.map (fun j => (arc i j).1) ∧
    (∀ r ∈ i.2.2.1, ∃ j ∈ walk, ((arc i j).1, (arc i j).2.1) = r) ∧
    (walk.map fun j => (arc i j).2.2).sum ≤ i.2.2.2

-- Removing a stretch `b` and the second of two occurrences of an arc around it keeps a walk
-- qualifying, provided each required pair traversed in `b` is also traversed elsewhere.
private theorem qualifies_cut {i : DirectedRuralPostmanInstance} {a b c : List ℕ} {j : ℕ}
    (h : Qualifies i (a ++ j :: (b ++ j :: c)))
    (hb : ∀ r ∈ i.2.2.1, (∃ x ∈ b, ((arc i x).1, (arc i x).2.1) = r) →
      ∃ x ∈ a ++ j :: c, ((arc i x).1, (arc i x).2.1) = r) :
    Qualifies i (a ++ j :: c) := by
  obtain ⟨hlt, hchain, hclose, hcover, hsum⟩ := h
  refine ⟨fun x hx => hlt x ?_, ?_, ?_, fun r hr => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  · rw [List.isChain_split] at hchain ⊢
    have h2 := hchain.2
    rw [← List.cons_append, List.isChain_split] at h2
    exact ⟨hchain.1, h2.2⟩
  · have e : (j :: (b ++ j :: c)).getLast? = (j :: c).getLast? := by
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simpa [List.getLast?_append, List.head?_append, e] using hclose
  · obtain ⟨x, hx, hxr⟩ := hcover r hr
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx | rfl | hx
    · exact ⟨x, by simp [hx], hxr⟩
    · exact ⟨x, by simp, hxr⟩
    · exact hb r hr ⟨x, hx, hxr⟩
    · exact ⟨x, by simp, hxr⟩
    · exact ⟨x, by simp [hx], hxr⟩
  · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢
    omega

-- A qualifying walk can be shortened to one with at most `|A| (k + 1)` arcs, where `|A|` is the
-- number of arcs of the instance and `k` the number of distinct required pairs.
private theorem exists_short_qualifies {i : DirectedRuralPostmanInstance} :
    ∀ (n : ℕ) (w : List ℕ), w.length ≤ n → Qualifies i w →
      ∃ w', Qualifies i w' ∧ w'.length ≤ i.2.1.length * (i.2.2.1.toFinset.card + 1)
  | n, w, hn, hw => by
    by_cases hshort : w.length ≤ i.2.1.length * (i.2.2.1.toFinset.card + 1)
    · exact ⟨w, hw, hshort⟩
    · obtain ⟨j, hj⟩ : ∃ j, i.2.2.1.toFinset.card + 2 ≤ w.count j := by
        by_contra hno
        push Not at hno
        exact hshort (length_le_of_count_le hw.1 fun x => by have := hno x; omega)
      obtain ⟨a, b, c, rfl, hv⟩ := exists_cut (fun x => ((arc i x).1, (arc i x).2.1)) j _
        i.2.2.1.toFinset _ le_rfl hj
      have hlen : (a ++ j :: c).length < (a ++ j :: (b ++ j :: c)).length := by
        simp only [List.length_append, List.length_cons]
        omega
      cases n with
      | zero => simp at hn
      | succ n =>
        exact exists_short_qualifies n (a ++ j :: c) (by omega)
          (qualifies_cut hw fun r hr => hv r (List.mem_toFinset.mpr hr))

/-! ### The verifier -/

-- Each arc of a walk ends where the next one starts, and the last one where the first one starts,
-- exactly when the walk is a chain whose last arc ends where its first arc starts.
private theorem cycle_iff (i : DirectedRuralPostmanInstance) (walk : List ℕ) :
    (∀ p ∈ walk.zip (walk.drop 1 ++ walk.take 1), (arc i p.1).2.1 = (arc i p.2).1) ↔
      walk.IsChain (fun j k => (arc i j).2.1 = (arc i k).1) ∧
        walk.getLast?.map (fun j => (arc i j).2.1) = walk.head?.map (fun j => (arc i j).1) := by
  cases walk with
  | nil => simp
  | cons j rest =>
    have h := List.isChain_cons_append_singleton_iff_forall₂
      (R := fun j k => (arc i j).2.1 = (arc i k).1) (a := j) (l := rest) (b := j)
    rw [List.isChain_append, List.forall₂_iff_zip] at h
    simpa [List.getLast?_cons] using h.symm

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

open Classical in
/-- The check that an instance is well formed and that a walk qualifies is raw polynomial-time. -/
private theorem polyCheck : PolyRaw fun z : DirectedRuralPostmanInstance × List ℕ =>
    decide (WellFormed z.1 ∧ Qualifies z.1 z.2) := by
  have hz : PolyRaw fun z : DirectedRuralPostmanInstance × List ℕ =>
      z.2.zip (z.2.drop 1 ++ z.2.take 1) :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have hq (i : DirectedRuralPostmanInstance) (w : List ℕ) : Qualifies i w ↔ _ :=
    and_congr_right fun _ => and_assoc.symm.trans (and_congr_left' (cycle_iff i w).symm)
  simp only [hq, WellFormed, arc, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
    List.decide_exists_mem, ne_eq, decide_not]
  fun_prop

/-! ### Membership in NP -/

/-- **DIRECTED RURAL POSTMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedRuralPostman_mem_NP :
    directedRuralPostmanDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DirectedRuralPostmanFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyCheck
    (fun i w h => (of_decide_eq_true h).imp_right fun h => ⟨w, h⟩)
    (Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1)) fun i ⟨hi, w₀, hw₀⟩ => ?_
  · cases hx : bitDecode (α := DirectedRuralPostmanInstance) x <;>
      simp [directedRuralPostmanDec, hx]
  · obtain ⟨w, hw, hlen⟩ := exists_short_qualifies _ w₀ le_rfl hw₀
    refine ⟨w, decide_eq_true ⟨hi, hw⟩, ?_⟩
    have h₂ := PolyRaw.length_encode_snd_le i
    have hA := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans h₂)
    have hk := (List.toFinset_card_le i.2.2.1).trans ((PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2.2).trans ((PolyRaw.length_encode_snd_le i.2).trans h₂)))
    have hw' := PolyRaw.length_encode_list_le w _ fun j hj => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((hw.1 j hj).le.trans hA)
    simpa using hw'.trans
      (Nat.mul_le_mul_right _ (hlen.trans (Nat.mul_le_mul hA (Nat.succ_le_succ hk))))

end MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman
