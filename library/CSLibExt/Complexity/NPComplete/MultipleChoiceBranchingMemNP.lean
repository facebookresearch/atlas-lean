/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# MULTIPLE CHOICE BRANCHING belongs to NP

An instance `(n, A, K)` gives the vertices `0, …, n - 1`, the arcs `(tail, head, weight, class)`
in `A` and the bound `K`. A certificate gives the tail-head pairs of the arcs as two-entry lists,
the positions in `A` of the chosen arcs, their heads, classes and weights in the same order, a rank
for each chosen arc, the total weight `S` of the chosen arcs and the slack `S - K`. The check
`check i T` asks that

* the two-entry lists are the tail-head pairs, with no repetition, so that no two arcs have the
  same tail and head; every arc joins two distinct vertices below `n` and has a positive weight;
  `0 < K`;
* the positions are below the number of arcs and distinct, and the heads, classes and weights are
  those of the arcs at the positions; no head is repeated, and no class;
* every chosen arc entering the tail of a chosen arc has a lower rank than it;
* the weights add up to `S`, and `K` plus the slack is `S`.

The decoded checks read the two sums and the indexed arcs directly. To detect repeated entries,
they apply the frame-multiplicity check to the canonical encoding of each decoded list.

* `check_sound`: a passing certificate gives a well-formed instance with a solution.
* `check_complete`: in a well-formed instance, the certificate `certificateOf` of a solution passes
  the check.
* `length_cert_le`: for an instance decoded from a bit string `x` and any sublist of its arcs, the
  certificate of that sublist has at most `100 (|x| + 1)²` bits.
* `checkPoly`: a polynomial-time test agrees with `check` on every successful decoding.
* `multipleChoiceBranching_mem_NP`: the problem belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory

/-! ### The check on decoded instances -/

/-- The certificate: the tail-head pairs of the arcs as two-entry lists, the positions of the
chosen arcs in the arc list, their heads, classes and weights, a rank for each chosen arc, the
total weight of the chosen arcs, and its excess over the bound. -/
private abbrev Certificate :=
  List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ

/-- The arc at a position of the arc list, `(0, 0, 0, 0)` past its end. -/
private abbrev arcAt (A : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  A.getD k (0, 0, 0, 0)

/-- A list `g` of two entries, `a` and then `b`. -/
private def twoB (a b : ℕ) (g : List ℕ) : Bool :=
  decide (g.length = 2) && decide (g.getD 0 0 = a) && decide (g.getD 1 0 = b)

/-- The rank condition at the chosen arc at position `k` of the arc list `A`, of rank `r`: every
chosen arc entering its tail has a lower rank. The heads `Hd` and the ranks `Rk` of the chosen
arcs are listed in the same order. -/
private def rankB (A : List (ℕ × ℕ × ℕ × ℕ)) (Hd Rk : List ℕ) (k r : ℕ) : Bool :=
  decide (Hd.length = Rk.length) &&
    (Hd.zip Rk).all fun q => !decide (q.1 = (arcAt A k).1) || decide (q.2 < r)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultipleChoiceBranchingInstance) (T : Certificate) : Bool :=
  (decide (i.2.1.length = T.1.length) && (i.2.1.zip T.1).all fun p => twoB p.1.1 p.1.2.1 p.2) &&
    decide T.1.Nodup &&
    i.2.1.all (fun a => decide (a.1 < i.1) && decide (a.2.1 < i.1) && !decide (a.1 = a.2.1) &&
      decide (0 < a.2.2.1)) &&
    decide (0 < i.2.2) &&
    T.2.1.all (fun k => decide (k < i.2.1.length)) && decide T.2.1.Nodup &&
    (decide (T.2.1.length = T.2.2.1.length) &&
      (T.2.1.zip T.2.2.1).all fun p => decide (p.2 = (arcAt i.2.1 p.1).2.1)) &&
    decide T.2.2.1.Nodup &&
    (decide (T.2.1.length = T.2.2.2.1.length) &&
      (T.2.1.zip T.2.2.2.1).all fun p => decide (p.2 = (arcAt i.2.1 p.1).2.2.2)) &&
    decide T.2.2.2.1.Nodup &&
    (decide (T.2.1.length = T.2.2.2.2.1.length) &&
      (T.2.1.zip T.2.2.2.2.1).all fun p => decide (p.2 = (arcAt i.2.1 p.1).2.2.1)) &&
    (decide (T.2.1.length = T.2.2.2.2.2.1.length) &&
      (T.2.1.zip T.2.2.2.2.2.1).all fun p => rankB i.2.1 T.2.2.1 T.2.2.2.2.2.1 p.1 p.2) &&
    decide (T.2.2.2.2.1.sum = T.2.2.2.2.2.2.1) &&
    decide (i.2.2 + T.2.2.2.2.2.2.2 = T.2.2.2.2.2.2.1)

/-! ### Soundness -/

-- It has the statement of the private `map_eq_of_zip` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, with another proof.
private theorem map_eq_of_zip {X Y : Type} (f : X → Y) {us : List X} {t : List Y}
    (hl : us.length = t.length) (h : ∀ p ∈ us.zip t, f p.1 = p.2) : us.map f = t := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  exact ⟨hl, fun hab => h _ hab⟩

private theorem eq_of_twoB {a b : ℕ} {g : List ℕ} (h : twoB a b g = true) : [a, b] = g := by
  simp only [twoB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, h₀⟩, h₁⟩ := h
  match g, hl with
  | [x, y], _ => simp_all

private theorem pair_mem_zip {X Y : Type} {xs : List X} {ys : List Y} {k : ℕ}
    (hx : k < xs.length) (hy : k < ys.length) : (xs[k], ys[k]) ∈ xs.zip ys :=
  List.mem_iff_getElem.2 ⟨k, by simp [hx, hy], by simp⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a solution. -/
private theorem check_sound {i : MultipleChoiceBranchingInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MultipleChoiceBranchingFeasible i := by
  classical
  obtain ⟨n, A, K⟩ := i
  obtain ⟨G, I, Hd, Cl, Wt, Rk, S, sl⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hGl, hGz⟩, hGnd⟩, harc⟩, hK⟩, hIl⟩, hInd⟩, ⟨hHl, hHz⟩⟩, hHnd⟩,
    ⟨hCl, hCz⟩⟩, hCnd⟩, ⟨hWl, hWz⟩⟩, ⟨hRl, hRz⟩⟩, hS⟩, hKS⟩ := h
  have hG : A.map (fun a => [a.1, a.2.1]) = G :=
    map_eq_of_zip _ hGl fun p hp => eq_of_twoB (hGz p hp)
  have hpairs : (A.map fun a => (a.1, a.2.1)).Nodup := by
    refine List.Nodup.of_map (fun p : ℕ × ℕ => [p.1, p.2]) ?_
    rw [List.map_map]
    exact hG ▸ hGnd
  have hAnd : A.Nodup := hpairs.of_map _
  have hHd : I.map (fun k => (arcAt A k).2.1) = Hd :=
    map_eq_of_zip _ hHl fun p hp => (hHz p hp).symm
  have hCd : I.map (fun k => (arcAt A k).2.2.2) = Cl :=
    map_eq_of_zip _ hCl fun p hp => (hCz p hp).symm
  have hWd : I.map (fun k => (arcAt A k).2.2.1) = Wt :=
    map_eq_of_zip _ hWl fun p hp => (hWz p hp).symm
  have hSA : ∀ k ∈ I, arcAt A k ∈ A := fun k hk => by
    rw [arcAt, List.getD_eq_getElem _ _ (hIl k hk)]
    exact List.getElem_mem _
  set Sl := I.map (arcAt A) with hSl
  have hSnd : Sl.Nodup := hInd.map_on fun x hx y hy hxy => by
    rw [arcAt, arcAt, List.getD_eq_getElem _ _ (hIl x hx),
      List.getD_eq_getElem _ _ (hIl y hy)] at hxy
    exact (hAnd.getElem_inj_iff).1 hxy
  have hmem : ∀ a, a ∈ A.filter (fun a => decide (a ∈ Sl)) ↔ a ∈ Sl := fun a => by
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact hSA k hk
  have hperm : (A.filter fun a => decide (a ∈ Sl)).Perm Sl :=
    (List.perm_ext_iff_of_nodup (hAnd.filter _) hSnd).2 hmem
  refine ⟨⟨hpairs, fun a ha => ?_, hK⟩, A.filter (fun a => decide (a ∈ Sl)), List.filter_sublist,
    ?_, fun a ha b hb hab => ?_, fun v hv => ?_, fun a ha b hb hab => ?_⟩
  · -- The arcs.
    have := harc a ha
    exact ⟨this.1.1.1, this.1.1.2, by simpa using this.1.2, this.2⟩
  · -- The weight.
    rw [(hperm.map _).sum_eq, hSl, List.map_map]
    change K ≤ (I.map fun k => (arcAt A k).2.2.1).sum
    rw [hWd]
    omega
  · -- Distinct heads.
    rw [hmem] at ha hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hb
    rw [List.inj_on_of_nodup_map (hHd ▸ hHnd) hk hk' hab]
  · -- No directed cycle.
    have hstep : ∀ p < I.length, ∀ q < I.length,
        Hd.getD q 0 = (arcAt A (I.getD p 0)).1 → Rk.getD q 0 < Rk.getD p 0 := by
      intro p hp q hq hpq
      have hpR : p < Rk.length := hRl ▸ hp
      have hqH : q < Hd.length := hHl ▸ hq
      have hqR : q < Rk.length := hRl ▸ hq
      have hr := hRz _ (pair_mem_zip hp hpR)
      simp only [rankB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
      have hq' := hr.2 _ (pair_mem_zip hqH hqR)
      rw [List.getD_eq_getElem _ _ hqH, List.getD_eq_getElem _ _ hp] at hpq
      rw [List.getD_eq_getElem _ _ hqR, List.getD_eq_getElem _ _ hpR]
      simpa [hpq] using hq'
    have hHdp : ∀ p < I.length, Hd.getD p 0 = (arcAt A (I.getD p 0)).2.1 := by
      intro p hp
      rw [← hHd, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
        List.getD_eq_getElem _ _ hp]
    have hrel : ∀ x y, (∃ a ∈ A.filter (fun a => decide (a ∈ Sl)), a.1 = x ∧ a.2.1 = y) →
        ∃ p < I.length, (arcAt A (I.getD p 0)).1 = x ∧ Hd.getD p 0 = y := by
      rintro x y ⟨a, ha, rfl, rfl⟩
      rw [hmem] at ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hk
      exact ⟨p, hp, by rw [List.getD_eq_getElem _ _ hp],
        by rw [hHdp p hp, List.getD_eq_getElem _ _ hp]⟩
    -- Along a path of chosen arcs, the ranks of the arcs entering its ends increase.
    have hpath : ∀ x y, Relation.TransGen
        (fun x y => ∃ a ∈ A.filter (fun a => decide (a ∈ Sl)), a.1 = x ∧ a.2.1 = y) x y →
        ∀ q < I.length, Hd.getD q 0 = x →
          ∃ p < I.length, Hd.getD p 0 = y ∧ Rk.getD q 0 < Rk.getD p 0 := by
      intro x y hxy
      induction hxy with
      | single hr =>
        intro q hq hqx
        obtain ⟨p, hp, hpx, hpy⟩ := hrel _ _ hr
        exact ⟨p, hp, hpy, hstep p hp q hq (hqx.trans hpx.symm)⟩
      | tail _ hr ih =>
        intro q hq hqx
        obtain ⟨p', hp', hp'y, hlt⟩ := ih q hq hqx
        obtain ⟨p, hp, hpx, hpy⟩ := hrel _ _ hr
        exact ⟨p, hp, hpy, hlt.trans (hstep p hp p' hp' (hp'y.trans hpx.symm))⟩
    have hend : ∃ q < I.length, Hd.getD q 0 = v := by
      cases hv with
      | single hr =>
        obtain ⟨q, hq, -, hqv⟩ := hrel _ _ hr
        exact ⟨q, hq, hqv⟩
      | tail _ hr =>
        obtain ⟨q, hq, -, hqv⟩ := hrel _ _ hr
        exact ⟨q, hq, hqv⟩
    obtain ⟨q, hq, hqv⟩ := hend
    obtain ⟨p, hp, hpv, hlt⟩ := hpath v v hv q hq hqv
    have hpq : p = q := by
      have hpH : p < Hd.length := hHl ▸ hp
      have hqH : q < Hd.length := hHl ▸ hq
      rw [List.getD_eq_getElem _ _ hpH] at hpv
      rw [List.getD_eq_getElem _ _ hqH] at hqv
      exact (hHnd.getElem_inj_iff).1 (hpv.trans hqv.symm)
    subst hpq
    exact lt_irrefl _ hlt
  · -- Distinct classes.
    rw [hmem] at ha hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hb
    rw [List.inj_on_of_nodup_map (hCd ▸ hCnd) hk hk' hab]

/-! ### Completeness -/

open Classical in
/-- The rank of a vertex `v` for the chosen arcs `A'`: the number of heads of chosen arcs from
which a path of chosen arcs leads to `v`. -/
private noncomputable def rankOf (A' : List (ℕ × ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((A'.map (·.2.1)).toFinset.filter fun u =>
    Relation.TransGen (fun x y => ∃ a ∈ A', a.1 = x ∧ a.2.1 = y) u v).card

-- Along a chosen arc `a`, entered at its tail by a chosen arc `b`, the rank increases.
private theorem rankOf_lt {A' : List (ℕ × ℕ × ℕ × ℕ)}
    (hacyc : ∀ v, ¬ Relation.TransGen (fun x y => ∃ a ∈ A', a.1 = x ∧ a.2.1 = y) v v)
    {a b : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ A') (hb : b ∈ A') (hba : b.2.1 = a.1) :
    rankOf A' b.2.1 < rankOf A' a.2.1 := by
  classical
  unfold rankOf
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b.2.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]
      exact ⟨⟨b, hb, rfl⟩, Relation.TransGen.single ⟨a, ha, hba.symm, rfl⟩⟩
    · simp only [Finset.mem_filter, not_and]
      exact fun _ => hacyc _
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.tail ⟨a, ha, hba.symm, rfl⟩⟩

private theorem rankOf_le (A' : List (ℕ × ℕ × ℕ × ℕ)) (v : ℕ) : rankOf A' v ≤ A'.length := by
  classical
  unfold rankOf
  exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by simp))

-- It has the statement of the private `mem_zip_map_self` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, with another proof.
private theorem mem_zip_map {X Y : Type} (f : X → Y) {us : List X} {p : X × Y}
    (h : p ∈ us.zip (us.map f)) : p.1 ∈ us ∧ p.2 = f p.1 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
  simp only [List.length_zip, List.length_map, Nat.min_self] at hk
  simp [List.getElem_mem]

private theorem mem_zip_map_map {X Y Z : Type} (f : X → Y) (g : X → Z) {l : List X} {p : Y × Z}
    (h : p ∈ (l.map f).zip (l.map g)) : ∃ a ∈ l, p = (f a, g a) := by
  rw [List.zip_map', List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl⟩

/-- The certificate of a list `A'` of arcs. -/
private noncomputable def certificateOf (i : MultipleChoiceBranchingInstance)
    (A' : List (ℕ × ℕ × ℕ × ℕ)) : Certificate :=
  (i.2.1.map (fun a => [a.1, a.2.1]), A'.map (fun a => i.2.1.idxOf a), A'.map (·.2.1),
    A'.map (·.2.2.2), A'.map (·.2.2.1), A'.map (fun a => rankOf A' a.2.1),
    (A'.map (·.2.2.1)).sum, (A'.map (·.2.2.1)).sum - i.2.2)

/-- **Completeness.** In a well-formed instance, a solution gives a passing certificate. -/
private theorem check_complete {i : MultipleChoiceBranchingInstance} (hw : WellFormed i)
    {A' : List (ℕ × ℕ × ℕ × ℕ)} (hsub : A'.Sublist i.2.1)
    (hK : i.2.2 ≤ (A'.map fun a => a.2.2.1).sum)
    (hhead : ∀ a ∈ A', ∀ b ∈ A', a.2.1 = b.2.1 → a = b)
    (hacyc : ∀ v, ¬ Relation.TransGen (fun x y => ∃ a ∈ A', a.1 = x ∧ a.2.1 = y) v v)
    (hclass : ∀ a ∈ A', ∀ b ∈ A', a.2.2.2 = b.2.2.2 → a = b) :
    check i (certificateOf i A') = true := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨hpairs, harcs, hK0⟩ := hw
  dsimp only at hsub hK hpairs harcs hK0
  have hAnd : A.Nodup := hpairs.of_map _
  have hA'nd : A'.Nodup := hsub.nodup hAnd
  have hmem : ∀ a ∈ A', a ∈ A := fun a ha => hsub.subset ha
  have hlt : ∀ a ∈ A', A.idxOf a < A.length := fun a ha =>
    List.idxOf_lt_length_iff.2 (hmem a ha)
  have hidx : ∀ a ∈ A', arcAt A (A.idxOf a) = a := fun a ha => by
    rw [arcAt, List.getD_eq_getElem _ _ (hlt a ha), List.getElem_idxOf]
  unfold certificateOf
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(List.length_map _).symm, fun p hp => ?_⟩, ?_⟩, fun a ha => ?_⟩, hK0⟩,
    fun k hk => ?_⟩, ?_⟩, ⟨by simp, fun p hp => ?_⟩⟩, ?_⟩, ⟨by simp, fun p hp => ?_⟩⟩, ?_⟩,
    ⟨by simp, fun p hp => ?_⟩⟩, ⟨by simp, fun p hp => ?_⟩⟩, trivial⟩, by omega⟩
  · -- The two-entry lists.
    obtain ⟨-, hp2⟩ := mem_zip_map _ hp
    rw [hp2]
    simp [twoB]
  · -- No two arcs with the same tail and head.
    have := hpairs.map (f := fun p : ℕ × ℕ => [p.1, p.2]) fun p q hpq => by
      simp only [List.cons.injEq, and_true] at hpq
      exact Prod.ext hpq.1 hpq.2
    simpa [List.map_map, Function.comp_def] using this
  · -- The arcs.
    have := harcs a ha
    simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · -- The positions.
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    exact hlt a ha
  · -- Distinct positions.
    exact hA'nd.map_on fun a ha b hb hab => by rw [← hidx a ha, ← hidx b hb, hab]
  · -- The heads.
    obtain ⟨a, ha, rfl⟩ := mem_zip_map_map _ _ hp
    simp only [hidx a ha]
  · exact hA'nd.map_on hhead
  · -- The classes.
    obtain ⟨a, ha, rfl⟩ := mem_zip_map_map _ _ hp
    simp only [hidx a ha]
  · exact hA'nd.map_on hclass
  · -- The weights.
    obtain ⟨a, ha, rfl⟩ := mem_zip_map_map _ _ hp
    simp only [hidx a ha]
  · -- The ranks.
    obtain ⟨a, ha, rfl⟩ := mem_zip_map_map _ _ hp
    simp only [rankB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hidx a ha]
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_zip_map_map _ _ hq
    by_cases hba : b.2.1 = a.1
    · have hlt := rankOf_lt hacyc ha hb hba
      rw [hba] at hlt
      simp [hba, hlt]
    · simp [hba]

/-! ### Polynomial-time checks on decoded data -/

open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

-- The executable bit-string version of `check` used by the verifier examples.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode q.1).any fun i => (bitDecode q.2).any (check i)

-- The simultaneous traversals in `check` and `rankB` also require equal lengths.
private theorem checkZip {σ α β : Type} [BitstringEncoding σ] [BitstringEncoding α]
    [BitstringEncoding β] {l : σ → List α} {r : σ → List β} {P : σ → α × β → Prop}
    (hl : Reads l) (hr : Reads r) (hp : Checks (fun z : σ × α × β => P z.1 z.2)) :
    Checks (fun x => (l x).length = (r x).length ∧ ∀ p ∈ (l x).zip (r x), P x p) := by
  have hz := BusRouting.Reads.zip hl hr (p := fun x a b => P x (a, b)) hp
  simp only [List.forall₂_iff_zip, Prod.forall] at hz ⊢
  exact hz

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst) in
private theorem checkNodup {σ α : Type} [BitstringEncoding σ] [BitstringEncoding α]
    {l : σ → List α} (hl : Reads l) (hc : PolyCanonical α) : Checks (fun x => (l x).Nodup) := by
  classical
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨C, hC, eC⟩ := polyCanonical_list hc
  refine ⟨_, (StreamScan.polyPair (hL.comp hC) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false), ?_⟩
  intro s x h
  simp only [Function.comp_apply, eC _ _ (eL h), FrameRows.countCheck_bitEncode, decide_eq_true_eq]

private theorem checkPoly : Checks (fun z : MultipleChoiceBranchingInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : MultipleChoiceBranchingInstance × Certificate => z) := Reads.self
  have hA := h.fst.snd.fst
  have hI := h.snd.snd.fst
  have hHd := h.snd.snd.snd.fst
  have hCl := h.snd.snd.snd.snd.fst
  have hWt := h.snd.snd.snd.snd.snd.fst
  have hRk := h.snd.snd.snd.snd.snd.snd.fst
  have hS := h.snd.snd.snd.snd.snd.snd.snd
  have ha := Decoded.Readable.get (hA.lift (γ := ℕ × ℕ)) Reads.self.snd.fst (0, 0, 0, 0)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and ?_ (Checks.eq (Decoded.Readable.add h.fst.snd.snd hS.snd) hS.fst)
  refine Checks.and ?_ (Checks.eq (Decoded.Readable.sum hWt) hS.fst)
  refine Checks.and ?_ (checkZip hI hRk ?_)
  · refine Checks.and ?_ (checkZip hI hWt (Checks.eq Reads.self.snd.snd ha.snd.snd.fst))
    refine Checks.and ?_ (checkNodup hCl polyCanonical_nat)
    refine Checks.and ?_ (checkZip hI hCl (Checks.eq Reads.self.snd.snd ha.snd.snd.snd))
    refine Checks.and ?_ (checkNodup hHd polyCanonical_nat)
    refine Checks.and ?_ (checkZip hI hHd (Checks.eq Reads.self.snd.snd ha.snd.fst))
    refine Checks.and ?_ (checkNodup hI polyCanonical_nat)
    refine Checks.and ?_ (Checks.all hI (Checks.lt Reads.self.snd (Decoded.Readable.len hA.lift)))
    refine Checks.and ?_ (Checks.lt (.const 0) h.fst.snd.snd)
    refine Checks.and ?_ (Checks.all hA ?_)
    · refine Checks.and (checkZip hA h.snd.fst ?_)
        (checkNodup h.snd.fst (polyCanonical_list polyCanonical_nat))
      simp only [twoB, Bool.and_eq_true, decide_eq_true_eq]
      exact ((Checks.lengthEq Reads.self.snd.snd (.const 2)).and
        (Checks.eq (Decoded.Readable.get Reads.self.snd.snd (.const 0) 0)
          Reads.self.snd.fst.fst)).and
        (Checks.eq (Decoded.Readable.get Reads.self.snd.snd (.const 1) 0)
          Reads.self.snd.fst.snd.fst)
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact (((Checks.lt Reads.self.snd.fst h.fst.fst.lift).and
        (Checks.lt Reads.self.snd.snd.fst h.fst.fst.lift)).and
        (Checks.eq Reads.self.snd.fst Reads.self.snd.snd.fst).not).and
        (Checks.lt (.const 0) Reads.self.snd.snd.snd.fst)
  · simp only [rankB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    apply checkZip hHd.lift hRk.lift
    exact (Checks.eq Reads.self.snd.fst ha.fst.lift).not.or
      (Checks.lt Reads.self.snd.snd Reads.self.fst.snd.snd)

/-! ### The certificate is short -/

/-- **The certificate is short.** For an instance decoded from a bit string `x` and any sublist of
its arcs, the certificate of that sublist is at most `100 (|x| + 1)²` bits long. -/
private theorem length_cert_le {x : List Bool} {i : MultipleChoiceBranchingInstance}
    (hx : bitDecode x = some i) {A' : List (ℕ × ℕ × ℕ × ℕ)} (hsub : A'.Sublist i.2.1) :
    (bitEncode (certificateOf i A')).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, K⟩ := i
  dsimp only at hsub
  set N := x.length
  have hA : A.length ≤ N := decoded_middle_list_length_le hx
  have hA' := hsub.length_le.trans hA
  -- A raw arc has room for the binary size of each field, even on noncanonical inputs.
  let width := fun a : ℕ × ℕ × ℕ × ℕ =>
    max a.1.size (max a.2.1.size (max a.2.2.1.size a.2.2.2.size))
  have hwidth : (A.map width).sum ≤ N := by
    obtain ⟨p, r, hx', -, hr⟩ := decoded_pair_parts hx
    obtain ⟨b, k, hr', hb, -⟩ := decoded_pair_parts hr
    refine (sum_le_of_decode width ?_ hb).trans ?_
    · intro s a hs
      obtain ⟨u, t, rfl, hu, ht⟩ := decoded_pair_parts hs
      obtain ⟨v, t', rfl, hv, ht'⟩ := decoded_pair_parts ht
      obtain ⟨w, c, rfl, hw, hc⟩ := decoded_pair_parts ht'
      have bound {y : List Bool} {n : ℕ} (hy : bitDecode y = some n) : n.size ≤ y.length + 1 := by
        rw [← show decodeNat y = n from Option.some.inj hy]
        exact MinimumEquivalentDigraph.size_decodeNat_le _
      simp only [width, max_le_iff, List.length_append, length_delimit]
      exact ⟨(bound hu).trans (by omega), (bound hv).trans (by omega),
        (bound hw).trans (by omega), (bound hc).trans (by omega)⟩
    · simp only [N, hx', hr', List.length_append, length_delimit]
      omega
  have fields (a) (ha : a ∈ A) := (List.le_sum_of_mem (List.mem_map_of_mem (f := width) ha)).trans
    hwidth
  simp only [width, max_le_iff] at fields
  have hG := length_bitEncode_list_le (l := A.map fun a => [a.1, a.2.1])
    (m := 2 * (2 * N + 1)) (by
      simp only [List.forall_mem_map]
      intro a ha
      apply list_nat_encode_length_le _ N
      simpa using And.intro (fields a ha).1 (fields a ha).2.1)
  rw [List.length_map] at hG
  have hG' := hG.trans (Nat.mul_le_mul_right _ hA)
  have mapped (f : ℕ × ℕ × ℕ × ℕ → ℕ) (hf : ∀ a ∈ A', (f a).size ≤ N) :
      (bitEncode (A'.map f)).length ≤ N * (2 * N + 1) := by
    refine (list_nat_encode_length_le _ N (by simpa only [List.forall_mem_map] using hf)).trans ?_
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ hA'
  have hI := mapped (fun a => A.idxOf a) fun a ha => (size_le_self _).trans
    ((List.idxOf_lt_length_iff.2 (hsub.subset ha)).le.trans hA)
  have hH := mapped (·.2.1) fun a ha => (fields a (hsub.subset ha)).2.1
  have hC := mapped (·.2.2.2) fun a ha => (fields a (hsub.subset ha)).2.2.2
  have hW := mapped (·.2.2.1) fun a ha => (fields a (hsub.subset ha)).2.2.1
  have hR := mapped (fun a => rankOf A' a.2.1) fun a _ =>
    (size_le_self _).trans ((rankOf_le A' _).trans hA')
  -- Each addition can cost at most one more bit than the larger operand.
  have total (l : List ℕ) (hl : ∀ w ∈ l, w.size ≤ N) : l.sum.size ≤ N + l.length := by
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.forall_mem_cons] at hl
      rw [List.sum_cons, List.length_cons]
      exact (size_add_le _ _).trans (by have := ih hl.2; omega)
  have hS := total (A'.map (·.2.2.1)) (by
    simp only [List.forall_mem_map]
    exact fun a ha => (fields a (hsub.subset ha)).2.2.1)
  rw [List.length_map] at hS
  have hsl := Nat.size_le_size (Nat.sub_le (A'.map (·.2.2.1)).sum K)
  simp only [certificateOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **MULTIPLE CHOICE BRANCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipleChoiceBranching_mem_NP :
    multipleChoiceBranchingDec ∈ Cslib.Complexity.NP := by
  classical
  have hnats : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have harcs : PolyDecodable (List (ℕ × ℕ × ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hinst : PolyDecodable MultipleChoiceBranchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod harcs polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hnats) (polyDecodable_prod hnats (polyDecodable_prod
      hnats (polyDecodable_prod hnats (polyDecodable_prod hnats (polyDecodable_prod hnats
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MultipleChoiceBranchingFeasible i)
    (check := fun i c => check i c = true) hinst hcert (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MultipleChoiceBranchingInstance) x <;>
      simp [multipleChoiceBranchingDec, hx]
  · rintro x i hx ⟨hw, A', hsub, hK, hhead, hacyc, hclass⟩
    exact ⟨certificateOf i A', check_complete hw hsub hK hhead hacyc hclass,
      by simpa using length_cert_le hx hsub⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
