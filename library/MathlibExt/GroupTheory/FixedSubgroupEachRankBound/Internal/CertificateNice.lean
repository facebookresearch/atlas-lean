/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.CertificateFits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LateVertices

/-!
# Representatives with a checked certificate are nice

Let a certificate that passes the check fit a representative, for words that represent the images of
the generators. Then its size and the lengths of the images of the generators under the automorphism
and its inverse bound all data of the representative on which the bounds for chains depend.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open FreeGroup

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {C : Code n}

private theorem le_tot {T : List (List (Sy n))} {i : ℕ} {s : Sy n} (h : s ∈ T.getD i []) :
    s.1.length ≤ tot T := by
  have h1 : T.getD i [] ∈ T := by
    by_contra h2
    rcases Nat.lt_or_ge i T.length with h3 | h3
    · rw [List.getD_eq_getElem _ _ h3] at h2
      exact h2 (List.getElem_mem h3)
    · rw [List.getD_eq_default _ _ h3] at h
      simp at h
  have h3 : s.1.length ≤ ((T.getD i []).map fun s => s.1.length).sum :=
    List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
  exact h3.trans (List.single_le_sum (by simp) _
    (List.mem_map_of_mem (f := fun l : List (Sy n) => (l.map fun s => s.1.length).sum) h1))

variable {hm : 0 < cm C} {r : Rep φ (Fin (cm C))}

private theorem IsP.exists_mem {x y : r.V} {L : List (Sy n)} (h : IsP hm r x L y)
    {e : FreeGroup (Fin n) × Fin (cm C)} (he : e ∈ r.T.sep x y) : ∃ s ∈ L, ed hm s = e := by
  have h1 := (h.odd_iff e).1 he
  by_contra hcon
  push Not at hcon
  have h2 : cnt hm L e = 0 := by
    unfold cnt
    rw [List.countP_eq_zero]
    intro s hs
    simpa using hcon s hs
  omega

private theorem norm_ed_le (s : Sy n) : (ed hm s).1.norm ≤ s.1.length := norm_mk_le

private theorem mem_rv {L : List (Sy n)} {s : Sy n} (h : s ∈ rv L) : ∃ s' ∈ L, s'.1 = s.1 := by
  unfold rv at h
  rw [List.mem_reverse, List.mem_map] at h
  obtain ⟨s', h1, rfl⟩ := h
  exact ⟨s', h1, rfl⟩

private theorem mem_shift {L : List (Sy n)} {u : Word n} {s : Sy n} (h : s ∈ shift u L) :
    ∃ s' ∈ L, s.1 = u ++ s'.1 := by
  unfold shift at h
  rw [List.mem_map] at h
  obtain ⟨s', h1, rfl⟩ := h
  exact ⟨s', h1, rfl⟩

namespace Fits

-- In this namespace the certificate fits the representative.
variable (H : Fits hm r)
include H

-- The size of the certificate bounds the size of the tree.
private theorem size_le : r.T.Size (Cert.size C) := by
  intro j j' g hg e he
  have h1 : ∀ j : Fin (cm C), idx hm (j : ℕ) = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  have hw : g.toWord.length ≤ 1 := hg
  have hQ := (H.Q j j.2).rv.append ((H.coc g.toWord).append ((H.Q j' j'.2).shift g.toWord))
  rw [← vt_smul] at hQ
  have hv1 : vt hm r ([], (j : ℕ), false) = r.T.src (1, j) := by
    simp only [vt, h1, ← one_eq_mk]; rfl
  have hv2 : vt hm r (g.toWord, (j' : ℕ), false) = r.T.src (g, j') := by
    simp only [vt, h1, mk_toWord]; rfl
  rw [hv1, hv2] at hQ
  rcases he with rfl | rfl | he
  · simp
  · exact hg.trans (by unfold Cert.size; omega)
  · obtain ⟨s, hs, rfl⟩ := hQ.exists_mem he
    refine (norm_ed_le s).trans ?_
    have hP : ∀ (i : ℕ) (s : Sy n), s ∈ cP C i → s.1.length ≤ tot C.2.1 := fun i s h => le_tot h
    have hQ' : ∀ (i : ℕ) (s : Sy n), s ∈ cQ C i → s.1.length ≤ tot C.2.2.1 := fun i s h => le_tot h
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨s', hs', h2⟩ := mem_rv hs
      have := hQ' _ _ hs'
      rw [← h2]; unfold Cert.size; omega
    rcases List.mem_append.1 hs with hs | hs
    · rcases hgw : g.toWord with _ | ⟨x, w⟩
      · rw [hgw] at hs
        simp [Cert.coc] at hs
      · rw [hgw] at hw hs
        have hw0 : w = [] := by
          rw [List.length_cons] at hw
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hw0
        have h3 : Cert.coc C [x] = cocStep C x [] := rfl
        rw [h3] at hs
        unfold cocStep at hs
        split_ifs at hs
        · simp only [Cert.shift, List.map_nil, List.append_nil] at hs
          have := hP _ _ hs
          unfold Cert.size; omega
        · rw [List.append_nil] at hs
          obtain ⟨s', hs', h2⟩ := mem_shift hs
          obtain ⟨s'', hs'', h4⟩ := mem_rv hs'
          have := hP _ _ hs''
          rw [h2, ← h4, List.length_append, List.length_singleton]
          unfold Cert.size; omega
    · obtain ⟨s', hs', h2⟩ := mem_shift hs
      have := hQ' _ _ hs'
      rw [h2, List.length_append]
      unfold Cert.size; omega

-- From here on the words in `A` represent the images of the generators under `φ`.
variable {A : List (Word n)} (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
include hA

-- The edges on the image of an edge `e` have distance at most the size of the certificate from
-- `φ e.1` in the group.
private theorem frame_le (e : FreeGroup (Fin n) × Fin (cm C)) (d : FreeGroup (Fin n) × Fin (cm C))
    (hd : d ∈ r.im e) : ((φ e.1)⁻¹ * d.1).norm ≤ Cert.size C := by
  obtain ⟨g, j⟩ := e
  set s : Sy n := (g.toWord, (j : ℕ), false) with hs
  have h1 : ed hm s = (g, j) := by
    simp only [ed, hs, mk_toWord]
    exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.2))
  obtain ⟨L, hL, hL'⟩ := H.img hA s
  have h2 := joins (hm := hm) (r := r) s
  rw [h1] at h2
  rw [Rep.im_eq h2] at hd
  obtain ⟨s', hs', rfl⟩ := hL.exists_mem hd
  rw [hL'] at hs'
  obtain ⟨s'', hs'', h3⟩ := mem_shift hs'
  have h4 : (φ g)⁻¹ * (ed hm s').1 = FreeGroup.mk s''.1 := by
    simp only [ed, h3, ← mul_mk, mk_sbst hA, hs, mk_toWord]; group
  simp only [h4]
  refine norm_mk_le.trans ?_
  have h5 : s''.1.length ≤ tot C.2.2.2.1 := by
    simp only [hs, Bool.false_eq_true, ite_false] at hs''
    exact le_tot hs''
  unfold Cert.size; omega

-- If the test of the turns passes, the paths listed for the images of the edges do not backtrack,
-- and their translates take legal turns.
private theorem chain_of_chk5 (h5 : chk5 A C = true) : Reduced hm ∧ ∀ j < cm C, ∀ u : Word n,
    (shift u (cI C j)).IsChain fun s s' => r.LegalTurn (vt hm r s') (ed hm s) (ed hm s') := by
  unfold chk5 at h5
  rw [List.all_eq_true] at h5
  have h1 : ∀ j < cm C, ∀ k, ∀ hk : k + 1 < (cI C j).length,
      ed hm ((fs A C)^[2 * cm C] (flp (cI C j)[k])) ≠
        ed hm ((fs A C)^[2 * cm C] (cI C j)[k + 1]) := by
    intro j hj k hk
    have h2 := h5 j (List.mem_range.2 hj)
    rw [List.all_eq_true] at h2
    have h3 := h2 k (List.mem_range.2 (by omega))
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk] at h3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h3
    rwa [key_eq_iff hm] at h3
  -- consecutive symbols share a vertex
  have hvt : ∀ {x y : r.V} {L : List (Sy n)}, IsP hm r x L y → ∀ k, ∀ hk : k + 1 < L.length,
      vt hm r (flp L[k]) = vt hm r L[k + 1] := by
    intro x y L
    induction L generalizing x with
    | nil => intro _ k hk; simp at hk
    | cons s L ih =>
      intro h k hk
      cases k with
      | zero =>
        cases L with
        | nil => simp at hk
        | cons s' L' => exact h.2.1
      | succ k => exact ih h.2 k (by simpa using hk)
  have hred : Reduced hm := by
    intro j hj
    rw [List.isChain_iff_getElem]
    intro k hk h2
    refine h1 j hj k hk ?_
    have h3 := oe_eq_of (hvt (H.I j hj).2 k hk) h2
    obtain ⟨c, δ, hc⟩ := oe_fs (C := C) (hm := hm) hA
    have hit : ∀ (l : ℕ) (s s' : Sy n), oe hm s = oe hm s' →
        oe hm ((fs A C)^[l] s) = oe hm ((fs A C)^[l] s') := by
      intro l
      induction l with
      | zero => exact fun _ _ h => h
      | succ l ih =>
        intro s s' h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ih _ _ (by rw [hc, hc, h])
    have h4 := hit (2 * cm C) _ _ h3
    simp only [oe, Prod.mk.injEq] at h4
    simp only [ed, Prod.mk.injEq]
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨hred, fun j hj u => ?_⟩
  -- translation of iterates
  have key : ∀ (l : ℕ) (u : Word n), ∃ g : FreeGroup (Fin n), ∀ (s : Sy n),
      ed hm ((fs A C)^[l] (u ++ s.1, s.2)) =
        (g * (ed hm ((fs A C)^[l] s)).1, (ed hm ((fs A C)^[l] s)).2) := by
    intro l
    induction l with
    | zero => intro u; exact ⟨FreeGroup.mk u, fun s => by simp [ed, ← mul_mk]⟩
    | succ l ih =>
      intro u
      obtain ⟨g, hg⟩ := ih (sbst A u)
      refine ⟨g, fun s => ?_⟩
      have h2 : fs A C (u ++ s.1, s.2) = (sbst A u ++ (fs A C s).1, (fs A C s).2) := by
        unfold fs sbst Equation.subst; simp
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h2, hg]
  obtain ⟨g, hg⟩ := key (2 * cm C) u
  rw [List.isChain_iff_getElem]
  intro k hk
  have hk' : k + 1 < (cI C j).length := by simpa [shift] using hk
  have h2 : ∀ i (hi : i < (shift u (cI C j)).length), (shift u (cI C j))[i] =
      (u ++ ((cI C j)[i]'(by simpa [shift] using hi)).1,
        ((cI C j)[i]'(by simpa [shift] using hi)).2) := by
    intro i hi; simp [shift]
  rw [h2, h2]
  set s := (cI C j)[k]
  set s' := (cI C j)[k + 1]
  have h3 : vt hm r (flp s) = vt hm r s' := hvt (H.I j hj).2 k hk'
  have h4 : vt hm r (flp (u ++ s.1, s.2)) = vt hm r (u ++ s'.1, s'.2) := by
    have e1 := vt_shift (hm := hm) (r := r) u s.1 (s.2.1, !s.2.2)
    have e2 := vt_shift (hm := hm) (r := r) u s'.1 s'.2
    have e3 : vt hm r (flp (u ++ s.1, s.2)) = FreeGroup.mk u • vt hm r (flp s) := e1
    rw [e2, e3, h3]
  rw [← h4]
  refine (H.legalTurn_iff hA hred h4).2 fun h5 => h1 j hj k hk' ?_
  have h6 := hg (flp s)
  have h7 : (u ++ (flp s).1, (flp s).2) = flp (u ++ s.1, s.2) := rfl
  rw [h7, h5, hg s'] at h6
  simp only [Prod.mk.injEq, mul_right_inj] at h6
  exact Prod.ext h6.1.symm h6.2.symm

-- If the tests of the turns and of the lengths pass, the representative is nice for every bound `N`
-- for the size of the certificate and for the lengths of the images of the generators under the
-- automorphism and its inverse.
public theorem nice (h5 : chk5 A C = true) (h6 : chk6 C = true) {N : ℕ} (hN : Cert.size C ≤ N)
    (h1 : ∀ i, (φ (of i)).norm ≤ N) (h2 : ∀ i, (φ.symm (of i)).norm ≤ N) : r.Nice N := by
  obtain ⟨hred, hleg⟩ := H.chain_of_chk5 hA h5
  have : Nonempty (Fin (cm C)) := ⟨⟨0, hm⟩⟩
  have hmod : ∀ j : Fin (cm C), (j : ℕ) % cm C = j := fun j => Nat.mod_eq_of_lt j.2
  have hidx : ∀ j : Fin (cm C), idx hm (j : ℕ) = j := fun j => Fin.ext (hmod j)
  -- the image path of an edge
  have himg : ∀ (e : FreeGroup (Fin n) × Fin (cm C)), ∃ s : Sy n, ed hm s = e ∧
      IsP hm r (r.f (vt hm r s)) (shift (sbst A e.1.toWord) (cI C e.2))
        (r.f (vt hm r (flp s))) := by
    rintro ⟨g, j⟩
    refine ⟨(g.toWord, (j : ℕ), false), ?_, ?_⟩
    · simp only [ed, mk_toWord, hidx]
    · obtain ⟨L, hL, hL'⟩ := H.img hA (g.toWord, (j : ℕ), false)
      rw [hL'] at hL
      simpa only [Bool.false_eq_true, ite_false, hmod] using hL
  have htt : r.IsTrainTrack := by
    have hlegal : ∀ (e : FreeGroup (Fin n) × Fin (cm C)), ∃ x y, r.T.Joins e x y ∧
        r.LegalPath (r.f x) (r.f y) ∧ r.f x ≠ r.f y := by
      intro e
      obtain ⟨s, hs, hp⟩ := himg e
      refine ⟨vt hm r s, vt hm r (flp s), by rw [← hs]; exact joins s,
        hp.legalPath (hleg _ e.2.2 _), (H.dir_fs hA hred s).ne⟩
    have hboth : ∀ {e : FreeGroup (Fin n) × Fin (cm C)} {x y : r.V}, r.T.Joins e x y →
        r.LegalPath (r.f x) (r.f y) ∧ r.f x ≠ r.f y := by
      intro e x y h
      obtain ⟨x', y', h3, h4, h7⟩ := hlegal e
      by_cases hx : x = x'
      · subst hx
        obtain rfl := h.right_unique h3
        exact ⟨h4, h7⟩
      · have hxy : x = y' := by
          rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h3 with ⟨e3, e4⟩ | ⟨e3, e4⟩
          · exact (hx (e1.symm.trans e3)).elim
          · exact e1.symm.trans e4
          · exact e1.symm.trans e4
          · exact (hx (e1.symm.trans e3)).elim
        subst hxy
        obtain rfl := h.right_unique h3.symm
        exact ⟨h4.symm, h7.symm⟩
    exact ⟨fun h => (hboth h).1, fun h => (hboth h).2⟩
  have hcard : 2 * Fintype.card (Fin (cm C)) ≤ N := by
    rw [Fintype.card_fin]
    exact le_trans (by unfold Cert.size; omega) hN
  have hwt : ∀ (e : FreeGroup (Fin n) × Fin (cm C)) (l : Fin (cm C) → ℕ), Rep.wt l (r.im e) =
      ((cI C e.2).map fun s => l (idx hm s.2.1)).sum := by
    intro e l
    obtain ⟨s, hs, hp⟩ := himg e
    have h3 := joins (hm := hm) (r := r) s
    rw [hs] at h3
    rw [Rep.im_eq h3, (hp.geo (chain_shift (hred _ e.2.2) _)).2 l]
    simp only [shift, List.map_map]
    rfl
  refine ⟨htt, ⟨h1, h2, fun e d hd => (H.frame_le hA e d hd).trans hN⟩, ?_, hcard,
    fun v w h => Rep.late_injective htt hcard v w h, ?_⟩
  · intro j j' g hg e he
    exact (H.size_le j j' g hg e he).trans hN
  · unfold chk6 at h6
    rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true] at h6
    rcases h6 with h6 | h6
    · left
      intro e
      have h3 := h6 e.2 (List.mem_range.2 e.2.2)
      rw [decide_eq_true_eq] at h3
      have h4 := hwt e fun _ => 1
      have h7 : Rep.wt (fun _ => 1) (r.im e) = (r.im e).ncard := by
        unfold Rep.wt
        rw [finsum_mem_eq_finite_toFinset_sum _ (r.im_finite e),
          Set.ncard_eq_toFinset_card _ (r.im_finite e), Finset.card_eq_sum_ones]
      rw [h7] at h4
      have h8 : (r.im e).ncard = 1 := by rw [h4]; simp [h3]
      obtain ⟨d, hd⟩ := Set.ncard_eq_one.1 h8
      rw [hd]; exact Set.subsingleton_singleton
    · right
      have h3 : ∀ j : Fin (cm C), 1 ≤ cl C j ∧ cl C j ≤ cS C ∧ (cS C + 1) * cl C j ≤
          cS C * ((cI C j).map fun s => cl C (s.2.1 % cm C)).sum := by
        intro j
        have := h6 j (List.mem_range.2 j.2)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      have hSN : cS C ≤ N := le_trans (by unfold Cert.size; omega) hN
      refine ⟨fun j => cl C j, fun j => (h3 j).1, fun j => (h3 j).2.1.trans hSN, fun e => ?_⟩
      rw [hwt]
      obtain ⟨h4, h7, h8⟩ := h3 e.2
      have h9 : ((cI C e.2).map fun s => cl C (idx hm s.2.1 : Fin (cm C))).sum =
          ((cI C e.2).map fun s => cl C (s.2.1 % cm C)).sum := rfl
      rw [h9]
      set W := ((cI C e.2).map fun s => cl C (s.2.1 % cm C)).sum
      set l := cl C e.2
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hSN
      have hS : 1 ≤ cS C := h4.trans h7
      have h10 : l ≤ W := by
        by_contra h11
        push Not at h11
        have : cS C * W ≤ cS C * l := Nat.mul_le_mul_left _ h11.le
        nlinarith
      rw [hk]
      nlinarith

end Fits

end MetaMathlibExt.FreeSplitting.Internal.Cert
