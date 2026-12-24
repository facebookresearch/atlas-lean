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
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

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

The two sums are read with the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, every
item selected (`sumAddEq`), so no sum is computed here. Repeated entries are found with the
frame-multiplicity check of `Cslib.Complexity.PolynomialEncoding.FrameCount`, after the numbers are
put in canonical form by a finite-state scan mapped over the frames with
`Cslib.Complexity.PolynomialEncoding.FrameMap`.

* `check_sound`: a passing certificate gives a well-formed instance with a solution.
* `check_complete`: in a well-formed instance, the certificate `certificateOf` of a solution passes
  the check.
* `length_cert_le`: for an instance decoded from a bit string `x` and any sublist of its arcs, the
  certificate of that sublist has at most `100 (|x| + 1)²` bits.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `multipleChoiceBranching_mem_NP`: the problem belongs to NP.

One section, after the completeness proof, holds the helpers adapted from private declarations of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, each with a comment naming its source.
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

/-! ### Helpers copied from other modules

Each helper of this section is adapted from a private declaration of another module, which its
comment names. -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

-- Adapted from the private lemmas `scan_nat_aux` and `scan_nat` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, with its private step and finish functions
-- `natStep` and `natFinish` written in place: the finite-state scan that copies the bits of a
-- number and adds a last bit `true` after a last bit `false` gives its canonical form.
private theorem scan_normalize (p : List Bool) :
    scan (fun (_ : Option Bool) (b : Bool) => (some b, [b]))
      (fun q => if q = some false then [true] else []) none p = normalizeNat p := by
  have hscan : ∀ (p : List Bool) (q : Option Bool),
      scan (fun (_ : Option Bool) (b : Bool) => (some b, [b]))
        (fun q => if q = some false then [true] else []) q p =
        p ++ if p.getLast?.or q = some false then [true] else [] := by
    intro p
    induction p with
    | nil => intro q; rfl
    | cons b p ih =>
      intro q
      simp only [scan, ih, List.cons_append]
      cases p <;> simp [List.getLast?_cons]
  rw [hscan, normalizeNat]
  cases h : p.getLast? with
  | none => simp
  | some b => cases b <;> simp

-- The numbers of a raw list of numbers, each normalized: the one-level form of the private
-- definition `canonRows` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private def normalizeFrames : List Bool → List Bool :=
  frameMap (fun (_ : Option Bool) (b : Bool) => (some b, [b]))
    (fun q => if q = some false then [true] else []) none

-- The numbers of a raw list of lists of numbers, each normalized: adapted from the private
-- definition `canonRows` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, with its private
-- `map2` unfolded.
private def normalizeTable : List Bool → List Bool :=
  frameMap (frameStep (fun (_ : Option Bool) (b : Bool) => (some b, [b]))
    (fun q => if q = some false then [true] else []) none) (fun _ => []) (false, none)

-- Adapted from the private definition `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, for any types and raw check `R`:
-- the instance and the certificate decode, and the check passes.
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine) in
-- Adapted from the private lemma `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, for any decodable types and any
-- polynomial-time raw check.
private theorem isPolyTime_verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verifier α β R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifier]

/-! ### Normalized lists and sums -/

-- Mapping a scan over the frames of a list decoding, where the scan sends each frame to the
-- encoding of its decoding, gives the encoding of the list.
private theorem frames_encode {α : Type} [BitstringEncoding α] (f : List Bool → List Bool)
    (hf : ∀ b a, bitDecode (α := α) b = some a → f b = bitEncode a) :
    ∀ (bs : List (List Bool)) (l : List α), bs.mapM (bitDecode (α := α)) = some l →
      (bs.map fun p => delimit (f p)).flatten = bitEncode l
  | [], l, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rfl
  | b :: bs, l, hm => by
    rw [List.mapM_cons] at hm
    cases hb : bitDecode (α := α) b with
    | none => simp [hb] at hm
    | some a =>
      cases hr : bs.mapM (bitDecode (α := α)) with
      | none => simp [hb, hr] at hm
      | some l' =>
        simp only [hb, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hm
        subst hm
        simp only [List.map_cons, List.flatten_cons, frames_encode f hf bs l' hr, hf b a hb]
        rfl

-- A raw list of numbers, normalized, is the encoding of its decoding.
private theorem normalizeFrames_eq_bitEncode {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) : normalizeFrames R = bitEncode as := by
  obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp h
  rw [Option.mem_def] at hbs hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, normalizeFrames,
    frameMap_frames]
  exact frames_encode _ (fun b a hb => by
    rw [scan_normalize, normalizeNat_eq_encode_decode, Option.some.inj hb]; rfl) bs as hm

-- A raw list of lists of numbers, normalized, is the encoding of its decoding.
private theorem normalizeTable_eq_bitEncode {R : List Bool} {as : List (List ℕ)}
    (h : bitDecode R = some as) : normalizeTable R = bitEncode as := by
  obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp h
  rw [Option.mem_def] at hbs hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, normalizeTable,
    frameMap_frames]
  exact frames_encode _ (fun b a hb => normalizeFrames_eq_bitEncode hb) bs as hm

-- The frame-multiplicity check with bound `2` on an encoded list says that it has no repeated
-- entry.
private theorem countCheck_encode {α : Type} [BitstringEncoding α] [DecidableEq α] (l : List α) :
    countCheck false (bitEncode l) [true, true] = decide l.Nodup := by
  have he : bitEncode l = ((l.map (bitEncode (α := α))).map delimit).flatten := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change delimit (bitEncode a) ++ bitEncode l = _
      rw [ih]
      rfl
  have hinj : Function.Injective (bitEncode (α := α)) := Computability.Encoding.encode_injective _
  rw [he, countCheck, undelimitBlocks_flatten_delimit]
  simp only
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one,
    List.all_eq_true]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

-- A raw list of numbers, normalized, passes the frame-multiplicity check with bound `2` exactly
-- when its decoding has no repeated entry.
private theorem countCheck_normalizeFrames {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) :
    countCheck false (normalizeFrames R) [true, true] = decide as.Nodup := by
  rw [normalizeFrames_eq_bitEncode h, countCheck_encode]

-- One normalized number is the encoding of a list of one entry.
private theorem delimit_normalizeNat_eq_bitEncode (r : List Bool) :
    delimit (normalizeNat r) = bitEncode [decodeNat r] := by
  change _ = delimit (bitEncode (decodeNat r)) ++ []
  rw [List.append_nil, normalizeNat_eq_encode_decode, BinaryNatEncoding.bitEncode_nat]

/-- The sum test: the SUBSET-SUM verifier on the target, the items and the slack, all selected. On
the encoding of a list of numbers it tests that their sum plus the slack is the target
(`sumAddEq_eq`). -/
private def sumAddEq (items slack target : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat target) ++ (items ++ delimit (normalizeNat slack)))
    (items.map (fun _ => true) ++ [true])

private theorem sumAddEq_eq (as : List ℕ) (slack target : List Bool) :
    sumAddEq (bitEncode as) slack target =
      decide (as.sum + decodeNat slack = decodeNat target) := by
  have hb : bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
    simpa [BinaryNatEncoding.bitEncode_nat] using
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap as
  have he : delimit (normalizeNat target) ++ (bitEncode as ++ delimit (normalizeNat slack)) =
      Cslib.Complexity.Karp.encodeSS (as ++ [decodeNat slack]) (decodeNat target) := by
    simp [hb, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hm : (bitEncode as).map (fun _ => true) ++ [true] =
      List.replicate ((bitEncode as).length + 1) true := by
    rw [List.map_const', List.replicate_succ']
  have hl : (as ++ [decodeNat slack]).length ≤ (bitEncode as).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode as)
    simp only [List.length_append, List.length_singleton]
    omega
  rw [sumAddEq, he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ hl]
  simp

/-! ### The check on raw bit strings -/

/-- The check on a raw instance `x = (n, A, K)` and a raw certificate
`w = (G, I, Hd, Cl, Wt, Rk, S, sl)`. Its conjuncts read, in order: every two-entry list of `G` has
the tail and the head of the arc at its place in `A`, and the normalized `G` has no repetition;
every arc has its tail and head below `n`, distinct, and a positive weight; `0 < K`; the positions
`I` are below the number of arcs, with no repetition; the heads `Hd`, classes `Cl` and weights `Wt`
are those of the arcs at the positions, with no repetition among the heads and among the classes;
for the chosen arc at each position, of rank `r`, every chosen arc entering its tail (a head of `Hd`
equal to the tail) has a rank below `r` (read in the context `delimit A ++ (delimit Hd ++ Rk)`);
the weights add up to `S`; and `K` plus the slack is `S`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 (fun _ a g => frameCountEq [false, true] g &&
      decide (decodeNat (frameAt [] g) = decodeNat (firstFrame a)) &&
      decide (decodeNat (frameAt [true] g) = decodeNat (firstFrame (afterFrame a)))) []
    (firstFrame (afterFrame x)) (firstFrame w) &&
    countCheck false (normalizeTable (firstFrame w)) [true, true] &&
    allF (fun n a => decide (decodeNat (firstFrame a) < decodeNat n) &&
        decide (decodeNat (firstFrame (afterFrame a)) < decodeNat n) &&
        !decide (decodeNat (firstFrame a) = decodeNat (firstFrame (afterFrame a))) &&
        decide (decodeNat [] < decodeNat (firstFrame (afterFrame (afterFrame a)))))
      (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    allF (fun A k => frameLt k A) (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    countCheck false (normalizeFrames (firstFrame (afterFrame w))) [true, true] &&
    all2 (fun A k h => decide (decodeNat h = decodeNat (firstFrame (afterFrame (frameAt k A)))))
      (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) &&
    countCheck false (normalizeFrames (firstFrame (afterFrame (afterFrame w)))) [true, true] &&
    all2 (fun A k c =>
        decide (decodeNat c = decodeNat (afterFrame (afterFrame (afterFrame (frameAt k A))))))
      (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    countCheck false (normalizeFrames (firstFrame (afterFrame (afterFrame (afterFrame w)))))
      [true, true] &&
    all2 (fun A k v =>
        decide (decodeNat v = decodeNat (firstFrame (afterFrame (afterFrame (frameAt k A))))))
      (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) &&
    all2 (fun c k r => all2 (fun d h t => !decide (decodeNat h = decodeNat (firstFrame d)) ||
          decide (decodeNat t < decodeNat (afterFrame d)))
        (delimit (firstFrame (frameAt k (firstFrame c))) ++ r) (firstFrame (afterFrame c))
        (afterFrame (afterFrame c)))
      (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (afterFrame (afterFrame w))) ++
          firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
      (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))) &&
    sumAddEq (normalizeFrames (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))))
      [] (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
        (afterFrame w))))))) &&
    sumAddEq (delimit (normalizeNat (afterFrame (afterFrame x))))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private abbrev verify : List Bool × List Bool → Bool :=
  verifier MultipleChoiceBranchingInstance Certificate checkRaw

/-! ### The raw check reads the decoded instance -/

-- The fields of a raw arc.
private theorem arc_fields {e : List Bool} {a : ℕ × ℕ × ℕ × ℕ} (he : bitDecode e = some a) :
    decodeNat (firstFrame e) = a.1 ∧ decodeNat (firstFrame (afterFrame e)) = a.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame e))) = a.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame e))) = a.2.2.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₅,
    Option.some.inj h₆⟩

-- A frame index past the end of a raw list reads the empty bit string.
private theorem frameAt_past_end {β : Type} [BitstringEncoding β] {X : List Bool} {xs : List β}
    (hX : bitDecode (α := List β) X = some xs) {j : List Bool} (h : xs.length ≤ decodeNat j) :
    frameAt j X = [] := by
  obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hX
  rw [Option.mem_def] at hbs hm
  have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  simp only [frameAt, hbs]
  exact List.getD_eq_default _ _ (by omega)

-- The fields of the raw arc at a raw position, those of `(0, 0, 0, 0)` past the end.
private theorem arcAt_fields {Ar : List Bool} {A : List (ℕ × ℕ × ℕ × ℕ)}
    (hA : bitDecode Ar = some A) (j : List Bool) :
    decodeNat (firstFrame (frameAt j Ar)) = (arcAt A (decodeNat j)).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt j Ar))) = (arcAt A (decodeNat j)).2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame (frameAt j Ar)))) =
        (arcAt A (decodeNat j)).2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame (frameAt j Ar)))) =
        (arcAt A (decodeNat j)).2.2.2 := by
  by_cases h : decodeNat j < A.length
  · rw [arcAt, List.getD_eq_getElem _ _ h]
    exact arc_fields (frameAt_decode hA h)
  · rw [arcAt, List.getD_eq_default _ _ (not_lt.1 h), frameAt_past_end hA (not_lt.1 h)]
    exact ⟨rfl, rfl, rfl, rfl⟩

-- The value of the frame of a raw list of numbers at a binary index, `0` past its end.
private theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (hr : bitDecode r = some row)
    (j : List Bool) : decodeNat (frameAt j r) = row.getD (decodeNat j) 0 := by
  by_cases h : decodeNat j < row.length
  · rw [List.getD_eq_getElem _ _ h]
    exact Option.some.inj (frameAt_decode hr h)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), frameAt_past_end hr (not_lt.1 h)]
    rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MultipleChoiceBranchingInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨G, I, Hd, Cl, Wt, Rk, S, sl⟩ := T
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hG, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hI, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hH, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hC, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hW, hw₅⟩ := decode_pair_fields hw₄
  obtain ⟨hR, hw₆⟩ := decode_pair_fields hw₅
  obtain ⟨hS, hsl⟩ := decode_pair_fields hw₆
  have h0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check]
  rw [all2_decode (Q := fun (a : ℕ × ℕ × ℕ × ℕ) (l : List ℕ) => twoB a.1 a.2.1 l) hA hG
      fun e g a l he hg => by
        obtain ⟨h₁, h₂, -⟩ := arc_fields he
        simp only [twoB, frameCountEq_decode hg, decodeNat_frameAt hg, h₁, h₂]
        rfl,
    normalizeTable_eq_bitEncode hG, countCheck_encode,
    allF_decode hA fun e a he => by
      rw [(arc_fields he).1, (arc_fields he).2.1, (arc_fields he).2.2.1],
    allF_decode hI fun u k hu => by rw [frameLt_decode hA, Option.some.inj hu],
    countCheck_normalizeFrames hI,
    all2_decode hI hH fun u v k h hu hv => by
      rw [(arcAt_fields hA u).2.1, Option.some.inj hu, Option.some.inj hv],
    countCheck_normalizeFrames hH,
    all2_decode hI hC fun u v k c hu hv => by
      rw [(arcAt_fields hA u).2.2.2, Option.some.inj hu, Option.some.inj hv],
    countCheck_normalizeFrames hC,
    all2_decode hI hW fun u v k c hu hv => by
      rw [(arcAt_fields hA u).2.2.1, Option.some.inj hu, Option.some.inj hv],
    all2_decode (Q := fun (k r : ℕ) => rankB A Hd Rk k r) hI hR fun u v k r hu hv => by
      simp only [rankB, firstFrame_delimit, afterFrame_delimit]
      rw [all2_decode hH hR fun h t a b hh ht => by
        rw [firstFrame_delimit, afterFrame_delimit, Option.some.inj hh,
          Option.some.inj ht, (arcAt_fields hA u).1, Option.some.inj hu,
          Option.some.inj hv]],
    normalizeFrames_eq_bitEncode hW, sumAddEq_eq, delimit_normalizeNat_eq_bitEncode, sumAddEq_eq,
    Option.some.inj hn, Option.some.inj hK, Option.some.inj hS,
    Option.some.inj hsl, h0]
  simp only [add_zero, List.sum_cons, List.sum_nil]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem isPolyTime_sumAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => sumAddEq (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have mask (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () u =
        u.map (fun _ => true) ++ [true] := by
    induction u <;> simp_all [scan]
  have hinst : IsPolyTime fun s =>
      delimit (normalizeNat (c s)) ++ (a s ++ delimit (normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyAppend ha ((hb.comp hn).comp polyDelimit))
  have hmask : IsPolyTime fun s => (a s).map (fun _ => true) ++ [true] := by
    have := ha.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ())
    simpa [Function.comp_def, mask] using this
  have h := (polyPair hinst hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  simpa [Function.comp_def, sumAddEq] using h

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hX.comp hF
  have hAr := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hG := hW.comp hF
  have hI := (hW.comp hA).comp hF
  have hH := ((hW.comp hA).comp hA).comp hF
  have hC := (((hW.comp hA).comp hA).comp hA).comp hF
  have hWt := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hR := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hS := ((((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hsl := ((((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA).comp hA
  have hlt : IsPolyTime fun s => (fun A k => frameLt k A) (firstFrame s) (afterFrame s) :=
    polyFrameLt hA hF
  have hmap : IsPolyTime normalizeFrames := polyFrameMap _ _ _
  have hcount : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => countCheck false (f s) [true, true] := fun hf =>
    (polyPair hf (polyConst [true, true])).comp (isPolyTime_countCheck false)
  -- The loop bodies, on `s = delimit c ++ delimit a ++ b`: `firstFrame s = c`,
  -- `firstFrame (afterFrame s) = a` and `afterFrame (afterFrame s) = b`.
  have h₁ := hA.comp hF
  have h₂ := hA.comp hA
  have htwo : IsPolyTime fun s => (fun _ a g => frameCountEq [false, true] g &&
      decide (decodeNat (frameAt [] g) = decodeNat (firstFrame a)) &&
      decide (decodeNat (frameAt [true] g) = decodeNat (firstFrame (afterFrame a))))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst [false, true]) h₂)
      (polyNatEq (polyFrameAt (polyConst []) h₂) (h₁.comp hF)))
      (polyNatEq (polyFrameAt (polyConst [true]) h₂) ((h₁.comp hA).comp hF))
  have harc : IsPolyTime fun s => (fun n a => decide (decodeNat (firstFrame a) < decodeNat n) &&
      decide (decodeNat (firstFrame (afterFrame a)) < decodeNat n) &&
      !decide (decodeNat (firstFrame a) = decodeNat (firstFrame (afterFrame a))) &&
      decide (decodeNat [] < decodeNat (firstFrame (afterFrame (afterFrame a)))))
      (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt ((hA.comp hA).comp hF) hF))
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF))))
      (polyNatLt (polyConst []) (((hA.comp hA).comp hA).comp hF))
  -- The raw arc at the position `firstFrame (afterFrame s)` of the raw arcs `firstFrame s`.
  have hat : IsPolyTime fun s => frameAt (firstFrame (afterFrame s)) (firstFrame s) :=
    polyFrameAt h₁ hF
  have hhead : IsPolyTime fun s => (fun A k h =>
      decide (decodeNat h = decodeNat (firstFrame (afterFrame (frameAt k A)))))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq h₂ ((hat.comp hA).comp hF)
  have hclass : IsPolyTime fun s => (fun A k c =>
      decide (decodeNat c = decodeNat (afterFrame (afterFrame (afterFrame (frameAt k A))))))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq h₂ (((hat.comp hA).comp hA).comp hA)
  have hweight : IsPolyTime fun s => (fun A k v =>
      decide (decodeNat v = decodeNat (firstFrame (afterFrame (afterFrame (frameAt k A))))))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq h₂ (((hat.comp hA).comp hA).comp hF)
  have hlower : IsPolyTime fun s => (fun d h t =>
      !decide (decodeNat h = decodeNat (firstFrame d)) ||
        decide (decodeNat t < decodeNat (afterFrame d)))
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq h₁ (hF.comp hF))) (polyNatLt h₂ (hF.comp hA))
  have hrank : IsPolyTime fun s => (fun c k r => all2 (fun d h t =>
      !decide (decodeNat h = decodeNat (firstFrame d)) ||
        decide (decodeNat t < decodeNat (afterFrame d)))
      (delimit (firstFrame (frameAt k (firstFrame c))) ++ r) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c))) (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hlower (polyPack ((polyFrameAt h₁ (hF.comp hF)).comp hF) h₂)
      ((hF.comp hA).comp hF) ((hF.comp hA).comp hA)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 htwo (polyConst []) hAr hG) (hcount (hG.comp (polyFrameMap _ _ _))))
    (polyAllF harc hn hAr)) (polyNatLt (polyConst []) hK)) (polyAllF hlt hAr hI))
    (hcount (hI.comp hmap))) (polyAll2 hhead hAr hI hH)) (hcount (hH.comp hmap)))
    (polyAll2 hclass hAr hI hC)) (hcount (hC.comp hmap)))
    (polyAll2 hweight hAr hI hWt))
    (polyAll2 hrank (polyPack hAr (polyPack hH hR)) hI hR))
    (isPolyTime_sumAddEq (hWt.comp hmap) (polyConst []) hS))
    (isPolyTime_sumAddEq ((hK.comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit)
      hsl hS)

private theorem polyVerify : IsPolyTime verify := by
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
  exact isPolyTime_verifier hinst hcert polyCheckRaw

/-! ### The certificate is short -/

-- The binary length of a sum is at most the sum of the binary lengths.
private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.size_le, pow_add]
  have h₁ := Nat.lt_size_self a
  have h₂ := Nat.lt_size_self b
  have h₃ : 2 ≤ 2 ^ a.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.2 ha)
  have h₄ : 2 ≤ 2 ^ b.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.2 hb)
  nlinarith

private theorem size_sum_le : ∀ l : List ℕ, l.sum.size ≤ (l.map Nat.size).sum
  | [] => by simp
  | a :: l => by
    simp only [List.sum_cons, List.map_cons]
    exact (size_add_le a l.sum).trans (Nat.add_le_add_left (size_sum_le l) _)

-- Each field of a raw arc has a canonical encoding no longer than the raw arc.
private theorem length_fields_le {b : List Bool} {a : ℕ × ℕ × ℕ × ℕ} (h : bitDecode b = some a) :
    (bitEncode a.1).length ≤ b.length ∧ (bitEncode a.2.1).length ≤ b.length ∧
      (bitEncode a.2.2.1).length ≤ b.length ∧ (bitEncode a.2.2.2).length ≤ b.length := by
  obtain ⟨b₁, r₁, hb, hb₁, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨b₂, r₂, hr₁e, hb₂, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨b₃, b₄, hr₂e, hb₃, hb₄⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hl : ∀ {r : List Bool} {m : ℕ}, bitDecode (α := ℕ) r = some m →
      (bitEncode m).length ≤ r.length + 1 := fun {r m} hr => by
    have e : (bitEncode m).length = m.size := BinaryNatEncoding.length_encodeNat m
    rw [e, ← Option.some.inj hr]
    exact MinimumEquivalentDigraph.size_decodeNat_le r
  have e₁ : (bitEncode a.1).length ≤ b₁.length + 1 := hl hb₁
  have e₂ : (bitEncode a.2.1).length ≤ b₂.length + 1 := hl hb₂
  have e₃ : (bitEncode a.2.2.1).length ≤ b₃.length + 1 := hl hb₃
  have e₄ : (bitEncode a.2.2.2).length ≤ b₄.length + 1 := hl hb₄
  rw [hb, hr₁e, hr₂e]
  simp only [List.length_append, length_delimit]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The certificate is short.** For an instance decoded from a bit string `x` and any sublist of
its arcs, the certificate of that sublist is at most `100 (|x| + 1)²` bits long. -/
private theorem length_cert_le {x : List Bool} {i : MultipleChoiceBranchingInstance}
    (hx : bitDecode x = some i) {A' : List (ℕ × ℕ × ℕ × ℕ)} (hsub : A'.Sublist i.2.1) :
    (bitEncode (certificateOf i A')).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, K⟩ := i
  dsimp only at hsub
  obtain ⟨nr, r₁, hxe, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ar, Kr, hr₁e, hAr, hKr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hAl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAr
  have hxl : Ar.length ≤ x.length := by
    rw [hxe, hr₁e]
    simp only [List.length_append, length_delimit]
    omega
  set N := x.length
  have hfield : ∀ a ∈ A, (bitEncode a.1).length ≤ N ∧ (bitEncode a.2.1).length ≤ N ∧
      (bitEncode a.2.2.1).length ≤ N ∧ (bitEncode a.2.2.2).length ≤ N := by
    have h₁ := sum_le_of_decode (α := ℕ × ℕ × ℕ × ℕ) (fun a => (bitEncode a.1).length)
      (fun b a hb => (length_fields_le hb).1) hAr
    have h₂ := sum_le_of_decode (α := ℕ × ℕ × ℕ × ℕ) (fun a => (bitEncode a.2.1).length)
      (fun b a hb => (length_fields_le hb).2.1) hAr
    have h₃ := sum_le_of_decode (α := ℕ × ℕ × ℕ × ℕ) (fun a => (bitEncode a.2.2.1).length)
      (fun b a hb => (length_fields_le hb).2.2.1) hAr
    have h₄ := sum_le_of_decode (α := ℕ × ℕ × ℕ × ℕ) (fun a => (bitEncode a.2.2.2).length)
      (fun b a hb => (length_fields_le hb).2.2.2) hAr
    intro a ha
    have e₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ × ℕ =>
      (bitEncode a.1).length) ha)
    have e₂ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ × ℕ =>
      (bitEncode a.2.1).length) ha)
    have e₃ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ × ℕ =>
      (bitEncode a.2.2.1).length) ha)
    have e₄ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ × ℕ =>
      (bitEncode a.2.2.2).length) ha)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hwsum := sum_le_of_decode (α := ℕ × ℕ × ℕ × ℕ) (fun a => (bitEncode a.2.2.1).length)
    (fun b a hb => (length_fields_le hb).2.2.1) hAr
  have hmem : ∀ a ∈ A', a ∈ A := fun a ha => hsub.subset ha
  have hA'l : A'.length ≤ N := (hsub.length_le).trans (by omega)
  -- The parts of the certificate; the lists of numbers through the public
  -- `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`, with the binary length of a
  -- number its encoding length.
  have hsize : ∀ v : ℕ, (bitEncode v).length = v.size := BinaryNatEncoding.length_encodeNat
  have hG := MinimumEquivalentDigraph.length_encode_list_le (A.map fun a => [a.1, a.2.1])
    (2 * (2 * N + 1))
    fun g hg => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      have hf := hfield a ha
      have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le [a.1, a.2.1] N
        fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact (hsize _).symm.trans_le hf.1
          · exact (hsize _).symm.trans_le hf.2.1
      simpa using this
  have hI := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (A'.map fun a => A.idxOf a) N fun k hk => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans
        ((List.idxOf_lt_length_iff.2 (hmem a ha)).le.trans (by omega))
  have hH := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (A'.map (·.2.1)) N
    fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact (hsize _).symm.trans_le (hfield a (hmem a ha)).2.1
  have hC := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (A'.map (·.2.2.2)) N
    fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact (hsize _).symm.trans_le (hfield a (hmem a ha)).2.2.2
  have hWt := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (A'.map (·.2.2.1)) N
    fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact (hsize _).symm.trans_le (hfield a (hmem a ha)).2.2.1
  have hR := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (A'.map fun a => rankOf A' a.2.1) N fun r hr => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans ((rankOf_le A' _).trans hA'l)
  -- The total weight has at most `N` bits.
  obtain ⟨ws, hws⟩ : ∃ ws : List ℕ, ws = A'.map fun a => a.2.2.1 := ⟨_, rfl⟩
  have hS : (bitEncode ws.sum).length ≤ N := by
    have e : (bitEncode ws.sum).length = ws.sum.size := BinaryNatEncoding.length_encodeNat _
    have h₁ := size_sum_le ws
    have h₂ : (ws.map Nat.size).sum ≤ (A.map fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.1.size).sum := by
      rw [hws, List.map_map]
      exact (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have h₃ : (A.map fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.1.size).sum ≤
        (A.map fun a : ℕ × ℕ × ℕ × ℕ => (bitEncode a.2.2.1).length).sum := by
      refine List.sum_le_sum fun a _ => ?_
      have : (bitEncode a.2.2.1).length = a.2.2.1.size := BinaryNatEncoding.length_encodeNat _
      omega
    omega
  have hsl : (bitEncode (ws.sum - K)).length ≤ N := by
    have e₁ : (bitEncode (ws.sum - K)).length = (ws.sum - K).size :=
      BinaryNatEncoding.length_encodeNat _
    have e₂ : (bitEncode ws.sum).length = ws.sum.size := BinaryNatEncoding.length_encodeNat _
    have := Nat.size_le_size (Nat.sub_le ws.sum K)
    omega
  subst hws
  simp only [List.length_map] at hG hI hH hC hWt hR
  have hm₁ : A.length * (2 * (2 * (2 * N + 1)) + 1) ≤ N * (2 * (2 * (2 * N + 1)) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hm₂ : A'.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ hA'l
  unfold certificateOf
  dsimp only
  -- The length of the encoding of a pair (the statement of the private `csp_s2_gen_pair` of
  -- `CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`).
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  rw [pair, pair, pair, pair, pair, pair, pair]
  nlinarith

/-- **MULTIPLE CHOICE BRANCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipleChoiceBranching_mem_NP :
    multipleChoiceBranchingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultipleChoiceBranchingInstance) x with
  | none =>
    simp only [multipleChoiceBranchingDec, hx, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro w _
    simp [verifier, hx]
  | some i =>
    simp only [multipleChoiceBranchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, A', hsub, hK, hhead, hacyc, hclass⟩
      refine ⟨bitEncode (certificateOf i A'), ?_, ?_⟩
      · simpa using length_cert_le hx hsub
      · change verifier MultipleChoiceBranchingInstance Certificate checkRaw _ = true
        simp only [verifier, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hK hhead hacyc hclass
    · rintro ⟨w, -, hv⟩
      change verifier MultipleChoiceBranchingInstance Certificate checkRaw _ = true at hv
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifier, hw] at hv
      | some T =>
        simp only [verifier, hx, hw, Option.isSome_some, Bool.true_and] at hv
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
