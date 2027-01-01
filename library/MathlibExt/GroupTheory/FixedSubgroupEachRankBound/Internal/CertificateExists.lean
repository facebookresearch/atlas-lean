/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.CertificatePaths
import Mathlib.Data.List.GetD
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.CertificateFits

/-!
# Train track representatives have certificates that pass the check

Let a train track representative of `φ` with finitely many orbits of edges, at least one, map edges
to edges or stretch all edges. For any words that represent the images of the generators under `φ`,
some certificate passes the check. The lists of symbols in the one given here are the paths without
backtracking between the vertices in question.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open FreeGroup

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {C : Code n}
  {hm : 0 < cm C} {r : Rep φ (Fin (cm C))}

private theorem all_path {E : Sy n → Sy n → Bool} {x y : Sy n} {L : List (Sy n)}
    (hE : ∀ a b, vt hm r a = vt hm r b → E a b = true) (h : IsP hm r (vt hm r x) L (vt hm r y)) :
    ((List.range (L.length + 1)).all fun k => E ((lft x L).getD k s₀) ((rgt L y).getD k s₀)) =
      true := by
  induction L generalizing x with
  | nil =>
    rw [List.all_eq_true]
    intro k hk
    have hk : k = 0 := by simpa using hk
    subst hk
    exact hE _ _ h
  | cons s L ih =>
    rw [List.all_eq_true]
    intro k hk
    cases k with
    | zero => exact hE _ _ h.1
    | succ k =>
      have h1 := ih (x := flp s) h.2
      rw [List.all_eq_true] at h1
      exact h1 k (by simpa using hk)

private theorem getD_ofFn {β : Type} {k : ℕ} (f : Fin k → β) (d : β) (i : Fin k) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

namespace Fits

-- In this namespace the certificate fits the representative.
variable (H : Fits hm r)
include H

private theorem sideB_iff {j : ℕ} (hj : j < cm C) (s : Sy n) :
    sideB C j s = r.T.sd (1, idx hm j) (vt hm r s) := by
  have h1 := (H.pos s).rv.append (H.pos ([], j, false))
  have h2 : ∀ (L : List (Sy n)) e, cnt hm (rv L) e = cnt hm L e := by
    intro L e
    unfold cnt rv
    rw [List.countP_reverse, List.countP_map]
    rfl
  have h3 : key C (([], j, false) : Sy n) = ([], j) := by
    simp [key, Nat.mod_eq_of_lt hj]
  have h4 : ed hm (([], j, false) : Sy n) = (1, idx hm j) := by
    simp [ed, ← one_eq_mk]
  have h5 := h1.odd_iff (1, idx hm j)
  have h6 : vt hm r ([], j, false) = r.T.src (1, idx hm j) := by
    simp only [vt, ← one_eq_mk]; rfl
  rw [h6, r.T.sd_src, cnt_append, h2] at h5
  unfold sideB
  rw [← h3, occ_eq hm, h4, cnt_append]
  rcases hs : r.T.sd (1, idx hm j) (vt hm r s) with _ | _
  · rw [hs] at h5
    simp only [ne_eq, not_true_eq_false, false_iff] at h5
    simp only [decide_eq_false_iff_not]; exact h5
  · rw [hs] at h5
    simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, true_iff] at h5
    simp only [decide_eq_true_eq]; exact h5

-- The check passes for a certificate that fits a train track representative, if the words in `A`
-- represent the images of the generators under `φ`, the listed images of the edges do not
-- backtrack, and the tests of the sides and of the lengths pass.
private theorem chkB {A : List (Word n)} (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
    (htt : r.IsTrainTrack) (hred : Reduced hm)
    (hT : ∀ (j j' : Fin (cm C)) (b c : Bool), ∃ w ∈ cT C,
      r.T.sd (1, j) (vt hm r (w, j', b)) = c)
    (hs : (∀ j < cm C, (cI C j).length = 1) ∨ ∀ j < cm C, 1 ≤ cl C j ∧ cl C j ≤ cS C ∧
      (cS C + 1) * cl C j ≤ cS C * ((cI C j).map fun s => cl C (s.2.1 % cm C)).sum) :
    Cert.chkB A C = true := by
  have hidx : ∀ j : Fin (cm C), idx hm (j : ℕ) = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  have hV : ∀ a b, vt hm r a = vt hm r b → eqvB C a b = true := fun a b h => (H.eqvB_iff a b).2 h
  have hF : ∀ a b, vt hm r a = vt hm r b → eqfB A C a b = true := by
    intro a b h
    unfold eqfB
    rw [hV a b h, hV _ _ (by rw [H.vt_fs hA, H.vt_fs hA, h])]; rfl
  have h1 : chk1 A C = true := by
    unfold chk1
    rw [List.all_eq_true]
    intro i _
    refine all_path hF ?_
    have h2 : vt hm r ([(i, true)], 0, false) = of i • vt hm r s₀ := by
      rw [vt_smul]; rfl
    rw [h2]; exact H.P i
  have h2 : chk2 A C = true := by
    unfold chk2
    rw [List.all_eq_true]
    exact fun j hj => all_path hF (H.Q j (List.mem_range.1 hj))
  have h3 : chk3 A C = true := by
    unfold chk3
    rw [List.all_eq_true]
    intro j hj
    obtain ⟨h4, h5⟩ := H.I j (List.mem_range.1 hj)
    rw [Bool.and_eq_true]
    refine ⟨by simpa using h4, all_path hV ?_⟩
    rw [H.vt_fs hA, H.vt_fs hA]; exact h5
  have h4 : chk4 C = true := by
    unfold chk4
    rw [List.all_eq_true]
    intro j hj
    rw [List.all_eq_true]
    intro j' hj'
    have hj := List.mem_range.1 hj
    have hj' := List.mem_range.1 hj'
    have key : ∀ b c : Bool, ∃ w ∈ cT C, sideB C j (w, j', b) = c := by
      intro b c
      obtain ⟨w, hw, hw'⟩ := hT ⟨j, hj⟩ ⟨j', hj'⟩ b c
      refine ⟨w, hw, ?_⟩
      rw [H.sideB_iff hj]
      have := hidx ⟨j, hj⟩
      simp only at this
      rw [this]; exact hw'
    simp only [Bool.and_eq_true, List.any_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact key false true
    · obtain ⟨w, hw, hw'⟩ := key false false
      exact ⟨w, hw, by rw [hw']; rfl⟩
    · exact key true true
    · obtain ⟨w, hw, hw'⟩ := key true false
      exact ⟨w, hw, by rw [hw']; rfl⟩
  have h5 : chk5 A C = true := by
    unfold chk5
    rw [List.all_eq_true]
    intro j hj
    have hj := List.mem_range.1 hj
    rw [List.all_eq_true]
    intro k hk
    have hk : k + 1 < (cI C j).length := by have := List.mem_range.1 hk; omega
    obtain ⟨-, h6⟩ := H.I j hj
    have h7 := h6.chain_legal (hred j hj) (htt.legal (joins (hm := hm) (r := r) ([], j, false)))
    rw [List.isChain_iff_getElem] at h7
    have h8 := h7 k hk
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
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
    have h9 := hvt h6 k hk
    rw [← h9] at h8
    have h10 := (H.legalTurn_iff hA hred h9).1 h8
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, key_eq_iff hm]
    exact h10
  have h6 : chk6 C = true := by
    unfold chk6
    rw [Bool.or_eq_true, List.all_eq_true, List.all_eq_true]
    rcases hs with hs | hs
    · left; intro j hj; rw [decide_eq_true_eq]; exact hs j (List.mem_range.1 hj)
    · right
      intro j hj
      obtain ⟨e1, e2, e3⟩ := hs j (List.mem_range.1 hj)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨e1, e2⟩, e3⟩
  unfold Cert.chkB
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Bool.and_true, decide_eq_true_eq]
  exact hm

end Fits

-- Let the words in `A` represent the images of the generators under `φ`, and let a train track
-- representative of `φ` with finitely many orbits of edges, at least one, map edges to edges or
-- stretch all edges. Then some certificate passes the check for `A`.
public theorem exists_code {m : ℕ} (hm : 0 < m) (r : Rep φ (Fin m)) (htt : r.IsTrainTrack)
    (hs : (∀ e, (r.im e).Subsingleton) ∨ ∃ S l, r.Grows S l) {A : List (Word n)}
    (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i [])) :
    ∃ C : Code n, chkB A C = true := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hidx : ∀ j : Fin m, idx hm (j : ℕ) = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  choose pth hp1 hp2 hp3 using fun x y : r.V => exists_isP (hm := hm) (r := r) x y
  set v₀ := vt hm r s₀ with hv₀
  have hth : ∀ p : Fin m × (Fin m × Bool) × Bool, ∃ w : Word n,
      r.T.sd (1, p.1) (vt hm r (w, p.2.1.1, p.2.1.2)) = p.2.2 := by
    rintro ⟨j, ⟨j', b⟩, c⟩
    obtain ⟨g, hg⟩ := r.thick (vt hm r ([], j', b)) (1, j) c
    refine ⟨g.toWord, ?_⟩
    have h1 := vt_shift (hm := hm) (r := r) g.toWord [] ((j' : ℕ), b)
    rw [List.append_nil, mk_toWord] at h1
    rw [h1]; exact hg
  choose th hth using hth
  let P : List (List (Sy n)) := List.ofFn fun i : Fin n => pth v₀ (of i • v₀)
  let Q : List (List (Sy n)) := List.ofFn fun j : Fin m => pth v₀ (vt hm r ([], j, false))
  let I : List (List (Sy n)) := List.ofFn fun j : Fin m =>
    pth (r.f (vt hm r ([], j, false))) (r.f (vt hm r ([], j, true)))
  let T : List (Word n) := (Finset.univ : Finset (Fin m × (Fin m × Bool) × Bool)).toList.map th
  obtain ⟨S, l, hSl⟩ : ∃ (S : ℕ) (l : Fin m → ℕ), (∀ e, (r.im e).Subsingleton) ∨ r.Grows S l := by
    rcases hs with hs | ⟨S, l, hs⟩
    · exact ⟨0, fun _ => 0, Or.inl hs⟩
    · exact ⟨S, l, Or.inr hs⟩
  let C : Code n := (m, P, Q, I, T, List.ofFn l, S)
  have hI : ∀ j : Fin m,
      cI C j = pth (r.f (vt hm r ([], j, false))) (r.f (vt hm r ([], j, true))) :=
    fun j => getD_ofFn _ _ j
  have hI' : ∀ j < m, cI C j = pth (r.f (vt hm r ([], j, false))) (r.f (vt hm r ([], j, true))) :=
    fun j hj => hI ⟨j, hj⟩
  have hl : ∀ j : Fin m, cl C j = l j := fun j => getD_ofFn _ _ j
  have hne : ∀ j < m, r.f (vt hm r ([], j, false)) ≠ r.f (vt hm r ([], j, true)) := fun j _ =>
    htt.ne (joins (hm := hm) (r := r) ([], j, false))
  have H : Fits (C := C) hm r := by
    refine ⟨fun i => ?_, fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
    · have : cP C i = pth v₀ (of i • v₀) := getD_ofFn _ _ i
      rw [this]; exact hp1 _ _
    · have : cQ C j = pth v₀ (vt hm r ([], j, false)) := getD_ofFn _ _ (⟨j, hj⟩ : Fin m)
      rw [this]; exact hp1 _ _
    · rw [hI' j hj]
      intro h1
      have h2 := hp1 (r.f (vt hm r ([], j, false))) (r.f (vt hm r ([], j, true)))
      rw [h1] at h2
      exact hne j hj h2
    · rw [hI' j hj]; exact hp1 _ _
  have hred : Fits.Reduced (C := C) hm := fun j hj => by rw [hI' j hj]; exact hp2 _ _
  have hwt : ∀ (j : ℕ) (hj : j < m) (l : Fin m → ℕ), Rep.wt l (r.im (1, ⟨j, hj⟩)) =
      ((cI C j).map fun s => l (idx hm s.2.1)).sum := by
    intro j hj l
    have h1 := joins (hm := hm) (r := r) ([], j, false)
    have h2 : ed hm (([], j, false) : Sy n) = (1, ⟨j, hj⟩) := by
      have := hidx ⟨j, hj⟩
      simp only at this
      simp only [ed, ← one_eq_mk, this]
    rw [h2] at h1
    rw [Rep.im_eq h1, hI' j hj]
    exact ((hp1 _ _).geo (hp2 _ _)).2 l
  refine ⟨C, H.chkB hA htt hred ?_ ?_⟩
  · intro j j' b c
    refine ⟨th (j, (j', b), c), ?_, hth (j, (j', b), c)⟩
    exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _))
  · rcases hSl with h1 | h1
    · left
      intro j hj
      have h2 := hwt j hj fun _ => 1
      have h3 : Rep.wt (fun _ => 1) (r.im (1, (⟨j, hj⟩ : Fin m))) = (r.im (1, ⟨j, hj⟩)).ncard := by
        unfold Rep.wt
        rw [finsum_mem_eq_finite_toFinset_sum _ (r.im_finite _),
          Set.ncard_eq_toFinset_card _ (r.im_finite _), Finset.card_eq_sum_ones]
      rw [h3] at h2
      have h4 : (r.im (1, (⟨j, hj⟩ : Fin m))).ncard ≤ 1 :=
        (Set.ncard_le_one (r.im_finite _)).2 fun a ha b hb => h1 _ ha hb
      have h5 := (H.I j hj).1
      have h6 := List.length_pos_of_ne_nil h5
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h2
      omega
    · right
      intro j hj
      have h2 : cl C j = l ⟨j, hj⟩ := hl ⟨j, hj⟩
      refine ⟨by rw [h2]; exact h1.pos _, by rw [h2]; exact h1.le _, ?_⟩
      have h3 : (S + 1) * l ⟨j, hj⟩ ≤ S * Rep.wt l (r.im (1, (⟨j, hj⟩ : Fin m))) :=
        h1.grow (1, ⟨j, hj⟩)
      rw [hwt j hj l] at h3
      have h4 : ((cI C j).map fun s => cl C (s.2.1 % cm C)) =
          (cI C j).map fun s => l (idx hm s.2.1) :=
        List.map_congr_left fun s _ => hl (idx hm s.2.1)
      rw [h4, h2]; exact h3

end MetaMathlibExt.FreeSplitting.Internal.Cert
