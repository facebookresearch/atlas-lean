/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopDefs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.HamPathEmitSpec
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Batteries.Data.List.Perm
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Hardness of two-processor no-wait open-shop scheduling

The main theorem is `satDec_polyManyOneRed_twoProcessorNoWaitOpenShop`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)

/-! ### Directed walks with a prescribed list of colours -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Tile := ℕ × ℕ × ℕ
private abbrev Job := ℕ × ℕ
private abbrev Bits := List Bool

private def walk {α β : Type} (src dst : α → β) : β → List α → β → Prop
  | a, [], b => a = b
  | a, x :: xs, b => a = src x ∧ walk src dst (dst x) xs b

private def visits (i : ℕ) : Tile := (1, i + 1, i + 1)
private def arcTile (e : ℕ × ℕ) : Tile := (2, e.1 + 1, e.2 + 1)
private def enter (i : ℕ) : Tile := (4, 0, i + 1)
private def leave (i : ℕ) : Tile := (5, i + 1, 0)

private def tiles (s t n : ℕ) (es : Edges) : List Tile :=
  (0, 0, s+1) :: (3, t+1, 0) :: ((List.range n).map visits ++ es.map arcTile ++
    (t :: es.map Prod.fst).map enter ++ (s :: es.map Prod.snd).map leave)

private def pattern (n m : ℕ) : List ℕ :=
  0 :: ((List.range (n-1)).flatMap (fun _ => [1, 2]) ++ [1, 3] ++
    (List.range (m+1-n)).flatMap (fun _ => [4, 2, 5]) ++
    (List.range n).flatMap (fun _ => [4, 5]))

private def Tour (ts : List Tile) (w : List ℕ) : Prop :=
  ∃ l : List Tile, l.Perm ts ∧ l.map Prod.fst = w ∧ walk (·.2.1) (·.2.2) 0 l 0

private theorem walk_append {α β : Type} {src dst : α → β} {a b c : β} {l r : List α}
    (h : walk src dst a l b) (g : walk src dst b r c) : walk src dst a (l ++ r) c := by
  induction l generalizing a with
  | nil => rw [walk] at h; exact h.symm ▸ g
  | cons x xs ih => exact ⟨h.1, ih h.2⟩

private theorem blocks_succ (k : ℕ) (cs : List ℕ) :
    (List.range (k+1)).flatMap (fun _ => cs) = cs ++ (List.range k).flatMap (fun _ => cs) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

private theorem route {n t : ℕ} {es : Edges} (s : ℕ) (p : List ℕ)
    (hp : (s :: p).IsChain (Path.arc n es)) (ht : (s :: p).getLast? = some t) :
    ∃ (u : Edges) (r : List Tile), u ⊆ es ∧ u.map Prod.fst ++ [t] = s :: p ∧
      u.map Prod.snd = p ∧ r.Perm ((s :: p).map visits ++ u.map arcTile) ∧
      r.map Prod.fst = (List.range p.length).flatMap (fun _ => [1, 2]) ++ [1] ∧
      walk (·.2.1) (·.2.2) (s+1) r (t+1) := by
  induction p generalizing s with
  | nil =>
    have hst : s = t := Option.some.inj ht
    subst t
    exact ⟨[], [visits s], List.nil_subset _, rfl, rfl, .refl _, rfl, rfl, rfl⟩
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := List.isChain_cons_cons.mp hp
    obtain ⟨u, r, hu, hf, hs, hr, hc, hw⟩ := ih a hp (by simpa using ht)
    refine ⟨(s,a) :: u, visits s :: arcTile (s,a) :: r, List.cons_subset.mpr ⟨ha.1, hu⟩,
      ?_, ?_, ?_, ?_, rfl, rfl, hw⟩
    · exact congrArg (s :: ·) hf
    · exact congrArg (a :: ·) hs
    · exact List.Perm.cons _ ((hr.cons _).trans List.perm_middle.symm)
    · rw [List.length_cons, blocks_succ, List.map_cons, List.map_cons, hc]; rfl

private def park (e : ℕ × ℕ) := [enter e.1, arcTile e, leave e.2]
private def spare (v : ℕ) := [enter v, leave v]

private theorem parking {α : Type} {f : α → List Tile} {cs : List ℕ}
    (h : ∀ a, (f a).map Prod.fst = cs ∧ walk (·.2.1) (·.2.2) 0 (f a) 0) (l : List α) :
    (l.flatMap f).map Prod.fst = (List.range l.length).flatMap (fun _ => cs) ∧
      walk (·.2.1) (·.2.2) 0 (l.flatMap f) 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, (h a).1, ih.1, List.length_cons, blocks_succ]
    exact ⟨rfl, walk_append (h a).2 ih.2⟩

private theorem park_perm (l : Edges) : (l.flatMap park).Perm
    (l.map arcTile ++ (l.map Prod.fst).map enter ++ (l.map Prod.snd).map leave) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    refine List.perm_iff_count.mpr fun x => ?_
    have := List.perm_iff_count.mp ih x
    simp only [List.flatMap_cons, List.map_cons, park, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega

private theorem spare_perm (l : List ℕ) : (l.flatMap spare).Perm (l.map enter ++ l.map leave) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact List.Perm.cons _ ((ih.cons _).trans List.perm_middle.symm)

private theorem tour_of_path {s t n : ℕ} {es : Edges} {p : List ℕ}
    (h : IsHamPath n es s t p) : Tour (tiles s t n es) (pattern n es.length) := by
  obtain ⟨hd, hn, hb, hs, ht, hc⟩ := h
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hs
  obtain ⟨u, r, hu, hf, hg, hr, hry, hrw⟩ := route s p hc ht
  have hv := (hd.subperm (l₂ := List.range n)
    (fun i hi => List.mem_range.mpr (hb i hi))).perm_of_length_le
    (by rw [List.length_range, hn])
  have du : u.Nodup := by
    rw [← hf] at hd
    exact (List.nodup_append.mp hd).1.of_map _
  let d := es.diff u
  have heu : (u ++ d).Perm es := by
    refine List.perm_iff_count.mpr fun x => ?_
    rw [List.count_append, show d = es.diff u from rfl, List.count_diff]
    have := (du.subperm hu).count_le x
    omega
  have hu' : (t :: es.map Prod.fst).Perm ((s :: p) ++ d.map Prod.fst) := by
    refine ((heu.symm.map Prod.fst).cons t).trans ?_
    rw [List.map_append, ← hf, List.append_assoc, List.singleton_append]
    exact List.perm_middle.symm
  have hv' : (s :: es.map Prod.snd).Perm ((s :: p) ++ d.map Prod.snd) := by
    refine ((heu.symm.map Prod.snd).cons s).trans ?_
    rw [List.map_append, hg]; rfl
  have hdlen := heu.length_eq
  have hulen := congrArg List.length hg
  simp only [List.length_append, List.length_map, List.length_cons] at hdlen hulen hn
  obtain ⟨hpc, hpw⟩ := parking (f := park) (cs := [4, 2, 5])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) d
  obtain ⟨hsc, hsw⟩ := parking (f := spare) (cs := [4, 5])
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (s :: p)
  refine ⟨(0, 0, s+1) :: (r ++ (3, t+1, 0) :: (d.flatMap park ++ (s :: p).flatMap spare)),
    ?_, ?_, rfl, walk_append hrw ⟨rfl, walk_append hpw hsw⟩⟩
  · apply List.Perm.cons
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    refine (hr.append ((park_perm d).append (spare_perm (s :: p)))).trans ?_
    refine List.perm_iff_count.mpr fun x => ?_
    have h1 := List.perm_iff_count.mp (hv.map visits) x
    have h2 := List.perm_iff_count.mp (heu.map arcTile) x
    have h3 := List.perm_iff_count.mp (hu'.map enter) x
    have h4 := List.perm_iff_count.mp (hv'.map leave) x
    simp only [List.map_append, List.count_append] at h1 h2 h3 h4 ⊢
    omega
  · rw [List.map_cons, List.map_append, hry, List.map_cons, List.map_append, hpc, hsc,
      List.length_cons, pattern, show n-1 = p.length by omega,
      show es.length+1-n = d.length by omega, hn]
    simp only [List.append_assoc]
    rfl

private def seen (a : Tile) : Option ℕ := if a.1 = 1 then some (a.2.1 - 1) else none

private theorem tile_cases {s t n : ℕ} {es : Edges} {a : Tile} (ha : a ∈ tiles s t n es) :
    a = (0, 0, s+1) ∨ a = (3, t+1, 0) ∨ (∃ i, a = visits i) ∨
    (∃ e ∈ es, a = arcTile e) ∨ 4 ≤ a.1 := by
  simp only [tiles, List.mem_cons, List.mem_append, List.mem_map] at ha
  rcases ha with rfl | rfl | (((⟨i, _, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨i, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (by exact Nat.le_refl _))))
  · exact .inr (.inr (.inr (.inr (by exact Nat.le_succ _))))

private theorem unroute {s t n : ℕ} {es : Edges} (k v : ℕ) (r : List Tile) (z : List ℕ)
    (hr : r ⊆ tiles s t n es) (hw : walk (·.2.1) (·.2.2) (v + 1) r 0)
    (hy : r.map Prod.fst = (List.range k).flatMap (fun _ => [1, 2]) ++ 1 :: 3 :: z) :
    ∃ p, (v :: p).Sublist (r.filterMap seen) ∧ p.length = k ∧
      (v :: p).getLast? = some t ∧ (v :: p).IsChain (fun i j => (i,j) ∈ es) := by
  induction k generalizing r v with
  | zero =>
    match r with
    | [] | [_] => simp at hy
    | a :: b :: r =>
      simp only [List.map_cons, List.range_zero, List.flatMap_nil, List.nil_append,
        List.cons.injEq] at hy
      have ha := tile_cases (hr List.mem_cons_self)
      have hb := tile_cases (hr (by simp : b ∈ a :: b :: r))
      have he : b = (3,t+1,0) := by
        rcases hb with rfl | rfl | ⟨i,rfl⟩ | ⟨e,_,rfl⟩ | h <;>
          first | rfl | (simp only [visits, arcTile] at hy; omega) | omega
      subst b
      have hv : a = visits v := by
        have h := hw.1
        rcases ha with rfl | rfl | ⟨i,rfl⟩ | ⟨e,_,rfl⟩ | h' <;>
          simp [visits, arcTile] at h hy ⊢ <;> omega
      subst a
      have ht : v = t := Nat.succ.inj hw.2.1
      subst v
      exact ⟨[], List.Sublist.cons_cons _ (List.nil_sublist _), rfl, rfl, by simp⟩
  | succ k ih =>
    rw [blocks_succ, List.append_assoc] at hy
    match r with
    | [] | [_] => simp at hy
    | a :: b :: r =>
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hy
      have ha := tile_cases (hr List.mem_cons_self)
      have hb := tile_cases (hr (by simp : b ∈ a :: b :: r))
      have hv : a = visits v := by
        have h := hw.1
        rcases ha with rfl | rfl | ⟨i,rfl⟩ | ⟨e,_,rfl⟩ | h' <;>
          simp [visits, arcTile] at h hy ⊢ <;> omega
      subst a
      have he : ∃ j, (v,j) ∈ es ∧ b = arcTile (v,j) := by
        have h : v+1 = b.2.1 := hw.2.1
        rcases hb with rfl | rfl | ⟨i, rfl⟩ | ⟨⟨i, j⟩, he, rfl⟩ | h'
        · exact ((by decide : (0 : ℕ) ≠ 2) hy.2.1).elim
        · exact ((by decide : (3 : ℕ) ≠ 2) hy.2.1).elim
        · exact ((by decide : (1 : ℕ) ≠ 2) hy.2.1).elim
        · have hvi : v = i := Nat.succ.inj h
          subst i; exact ⟨j, he, rfl⟩
        · omega
      obtain ⟨j, h, rfl⟩ := he
      obtain ⟨p, hp, hl, ht, hc⟩ := ih j r (fun _ hi => hr (by simp [hi])) hw.2.2 hy.2.2
      exact ⟨j :: p, hp.cons_cons _, by simp [hl], by simpa using ht, .cons_cons h hc⟩

private theorem path_of_tour {s t n : ℕ} {es : Edges}
    (h : Tour (tiles s t n es) (pattern n es.length)) : ∃ p, IsHamPath n es s t p := by
  obtain ⟨l, hl, hy, hw⟩ := h
  have hf := hl.filterMap seen
  have he : (tiles s t n es).filterMap seen = List.range n := by
    simp [tiles, seen, List.filterMap_map, Function.comp_def, visits, arcTile, enter, leave]
  rw [he] at hf
  cases l with
  | nil => simp [pattern] at hy
  | cons a r =>
    simp only [pattern, List.map_cons, List.cons.injEq, List.append_assoc, List.cons_append,
      List.nil_append] at hy
    have ha := tile_cases (hl.subset List.mem_cons_self)
    have h0 : a = (0,0,s+1) := by
      rcases ha with rfl | rfl | ⟨i,rfl⟩ | ⟨e,_,rfl⟩ | h <;>
        first | rfl | (simp only [visits, arcTile] at hy; omega) | omega
    subst a
    obtain ⟨p, hp, hlen, ht, hc⟩ := unroute (n-1) s r _
      (fun _ hi => hl.subset (List.mem_cons_of_mem _ hi)) hw.2 hy.2
    have hm : (s :: p).Perm (List.range n) :=
      (hp.subperm.trans hf.subperm).perm_of_length_le (by
        rw [List.length_range, List.length_cons]; omega)
    have hb (i) (hi : i ∈ s :: p) : i < n := List.mem_range.mp (hm.subset hi)
    exact ⟨s :: p, hm.nodup_iff.mpr List.nodup_range, hm.length_eq.trans List.length_range,
      hb, rfl, ht, hc.imp_of_mem_imp (fun i j hi hj h => ⟨h, hb i hi, hb j hj⟩)⟩

/-! ### Swaps and tight schedules -/

private def firstGap (p : Job × Job) : ℤ := (p.2.2 : ℤ) - p.1.1
private def lastGap (p : Job × Job) : ℤ := (p.2.1 : ℤ) - p.1.2
private def expandPairs (ps : List (Job × Job)) := ps.flatMap fun p => [p.1, p.2]

private def Swaps (js : List Job) : Prop :=
  ∃ ps, (expandPairs ps).Perm js ∧ walk firstGap lastGap 0 ps 0

private abbrev shop (js : List Job) : OpenShopSchedulingInstance :=
  (2, js.map (fun j => [j.1, j.2]), min (js.map Prod.fst).sum (js.map Prod.snd).sum)

private def Sized (b : ℕ) (j : Job) : Prop :=
  (4*b ≤ j.1 ∧ j.1 < 5*b ∧ b ≤ j.2 ∧ j.2 < 2*b) ∨
  (b ≤ j.1 ∧ j.1 < 2*b ∧ 4*b ≤ j.2 ∧ j.2 < 5*b)

private abbrev Row := Job × ℕ × ℕ

private def Apart (r s : Row) : Prop :=
  (r.2.1 + r.1.1 ≤ s.2.1 ∨ s.2.1 + s.1.1 ≤ r.2.1) ∧
  (r.2.2 + r.1.2 ≤ s.2.2 ∨ s.2.2 + s.1.2 ≤ r.2.2)

private def Fits (x y d : ℕ) (r : Row) : Prop :=
  x ≤ r.2.1 ∧ y ≤ r.2.2 ∧ r.2.1 + r.1.1 ≤ d ∧ r.2.2 + r.1.2 ≤ d ∧
    (r.2.1 + r.1.1 = r.2.2 ∨ r.2.2 + r.1.2 = r.2.1)

private theorem realise (ps : List (Job × Job)) (x y : ℕ)
    (h : walk firstGap lastGap ((x : ℤ) - y) ps 0) :
    ∃ (d : ℕ) (rs : List Row), x + ((expandPairs ps).map Prod.fst).sum = d ∧
      y + ((expandPairs ps).map Prod.snd).sum = d ∧ rs.map Prod.fst = expandPairs ps ∧
      rs.Pairwise Apart ∧ ∀ r ∈ rs, Fits x y d r := by
  induction ps generalizing x y with
  | nil =>
    simp only [walk] at h
    exact ⟨x, [], by simp [expandPairs], by simp [expandPairs]; omega, rfl, .nil, by simp⟩
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨he, hw⟩ := h
    simp only [firstGap] at he
    let t := x + a.1
    have ht : t = y + b.2 := by unfold t; omega
    have hd : ((t + b.1 : ℕ) : ℤ) - (t + a.2 : ℕ) = lastGap (a,b) := by
      simp only [lastGap]; omega
    obtain ⟨d, rs, h1, h2, h3, h4, h5⟩ := ih (t+b.1) (t+a.2) (hd.symm ▸ hw)
    refine ⟨d, (a,x,t) :: (b,t,y) :: rs, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [expandPairs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons] at h1 ⊢
      unfold t at h1; omega
    · simp only [expandPairs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.map_cons, List.sum_cons] at h2 ⊢
      omega
    · rw [List.map_cons, List.map_cons, h3]; rfl
    · rw [List.pairwise_cons, List.pairwise_cons, List.forall_mem_cons]
      refine ⟨⟨⟨.inl (le_refl _), .inr ht.ge⟩, ?_⟩, ?_, h4⟩
      · intro r hr
        have h := h5 r hr
        exact ⟨.inl ((Nat.le_add_right t _).trans h.1), .inl h.2.1⟩
      · intro r hr
        have h := h5 r hr
        exact ⟨.inl h.1, .inl (ht.ge.trans ((Nat.le_add_right t _).trans h.2.1))⟩
    · rintro r (hr : r ∈ _ :: _ :: _)
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [Fits]; unfold t at *; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [Fits]; unfold t at *; omega
      have := h5 r hr
      unfold Fits at this ⊢; unfold t at *; omega

private abbrev Ind (js : List Job) := Fin (shop js).2.1.length

private def jobAt (js : List Job) (i : Ind js) := js[i.val]'(by simpa [shop] using i.isLt)

private theorem lengths (js : List Job) (i : Ind js) :
    taskLength (shop js) 0 i = (jobAt js i).1 ∧ taskLength (shop js) 1 i = (jobAt js i).2 := by
  have hi : i.val < js.length := by simpa [shop] using i.isLt
  simp only [taskLength, jobAt, List.get_eq_getElem, shop, List.getElem_map]
  exact ⟨rfl, rfl⟩

private theorem apart_symm {a b : Row} (h : Apart a b) : Apart b a := ⟨h.1.symm, h.2.symm⟩

private theorem schedule_of_swaps {js : List Job} {b : ℕ}
    (hj : ∀ j ∈ js, Sized b j) (h : Swaps js) : TwoProcessorNoWaitOpenShopFeasible (shop js) := by
  obtain ⟨ps, hp, hw⟩ := h
  obtain ⟨d, rs, dx, dy, hr, hs, hf⟩ := realise ps 0 0 (by simpa using hw)
  have hd : (shop js).2.2 = d := by
    simp only [← (hp.map Prod.fst).sum_eq, ← (hp.map Prod.snd).sum_eq]
    omega
  have hp' : js.Perm (rs.map Prod.fst) := hr.symm ▸ hp.symm
  let idx (i : Ind js) : Fin js.length := ⟨i.val, by simpa [shop] using i.isLt⟩
  let pos (i : Ind js) : Fin rs.length :=
    ⟨(hp'.idxBij (idx i)).val, by simpa using (hp'.idxBij (idx i)).isLt⟩
  let row (i : Ind js) := rs.get (pos i)
  have he (i : Ind js) : (row i).1 = jobAt js i := by
    have := hp'.getElem_idxBij_eq_getElem (idx i)
    rw [List.getElem_map] at this
    exact this
  have hfit (i : Ind js) : Fits 0 0 d (row i) := hf _ (List.get_mem _ _)
  have hsep {i j : Ind js} (hne : i ≠ j) : Apart (row i) (row j) := by
    have hn : pos i ≠ pos j := by
      intro h
      have he : hp'.idxBij (idx i) = hp'.idxBij (idx j) :=
        Fin.ext (congrArg (fun k : Fin rs.length => k.val) h)
      exact hne (Fin.ext (congrArg (fun k : Fin js.length => k.val) (hp'.idxBij_injective he)))
    rcases lt_or_gt_of_ne hn with h | h
    · exact List.pairwise_iff_get.mp hs _ _ h
    · exact apart_symm (List.pairwise_iff_get.mp hs _ _ h)
  have hpos (i : Ind js) : 0 < (row i).1.1 ∧ 0 < (row i).1.2 := by
    rw [he]
    have hh := hj (jobAt js i) (List.getElem_mem _)
    unfold Sized at hh; omega
  have h0 (i : Ind js) : taskLength (shop js) 0 i = (row i).1.1 := by rw [he, (lengths js i).1]
  have h1 (i : Ind js) : taskLength (shop js) 1 i = (row i).1.2 := by rw [he, (lengths js i).2]
  let σ (p : Fin 2) (i : Ind js) := if p = 0 then (row i).2.1 else (row i).2.2
  refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p i j h
    by_contra hne
    have ha := hsep hne
    have := hpos i
    have := hpos j
    unfold Apart at ha
    unfold σ at h; split at h <;> omega
  · intro p i j h
    have ha := hsep (show j ≠ i from fun e => (ne_of_lt h) (congrArg (σ p) e))
    unfold Apart at ha
    change Fin 2 at p
    fin_cases p <;> simp [σ, h0, h1] at h ⊢ <;> omega
  · intro i p q hne
    have hh := (hfit i).2.2.2.2
    change Fin 2 at p q
    change (p : Fin 2) ≠ q at hne
    apply Set.disjoint_left.mpr
    intro z hz hw
    fin_cases p <;> fin_cases q <;> simp [σ, h0, h1] at hne hz hw <;> omega
  · intro p i
    have hh := hfit i
    unfold Fits at hh
    change Fin 2 at p
    rw [hd]
    fin_cases p <;> simp [σ, h0, h1] <;> omega
  · intro i
    rcases (hfit i).2.2.2.2 with hh | hh
    · exact ⟨0, 1, show (0 : Fin 2) ≠ 1 by decide, by rw [h0]; exact hh.symm⟩
    · exact ⟨1, 0, show (1 : Fin 2) ≠ 0 by decide, by rw [h1]; exact hh.symm⟩

private theorem packed (start len : Row → ℕ) (d : ℕ) (rs : List Row)
    (hn : rs ≠ []) (hs : rs.Pairwise Apart)
    (ha : ∀ a b, Apart a b → start a + len a ≤ start b ∨ start b + len b ≤ start a)
    (hf : ∀ a ∈ rs, 0 < len a ∧ start a + len a ≤ d) :
    ∃ a ∈ rs, start a + (rs.map len).sum ≤ d := by
  obtain ⟨a, hm, hmin⟩ := Finset.exists_min_image rs.toFinset start
    (by obtain ⟨v, l, h⟩ := List.exists_cons_of_ne_nil hn; exact ⟨v, by simp [h]⟩)
  have h := List.mem_toFinset.mp hm
  have hp := List.perm_cons_erase h
  have hlen := hp.length_eq
  rw [List.length_cons] at hlen
  have hh := List.pairwise_cons.mp (hp.pairwise hs apart_symm)
  refine ⟨a, h, ?_⟩
  rw [(hp.map len).sum_eq, List.map_cons, List.sum_cons]
  by_cases ht : rs.erase a = []
  · simpa only [ht, List.map_nil, List.sum_nil, Nat.add_zero] using (hf a h).2
  obtain ⟨b, hb, hd⟩ := packed start len d (rs.erase a) ht hh.2 ha
    (fun c hc => hf c (List.erase_subset hc))
  have hu := ha a b (hh.1 b hb)
  have hv := hmin b (List.mem_toFinset.mpr (List.erase_subset hb))
  have := (hf b (List.erase_subset hb)).1
  omega
termination_by rs.length
decreasing_by exact Nat.lt_of_succ_le hp.length_eq.ge

private theorem peel {b : ℕ} (hb : 0 < b) (rs : List Row) (x y d : ℕ)
    (hx : x ≤ d) (hy : y ≤ d) (hg : x < y + b ∧ y < x + b)
    (hd0 : d ≤ x + (rs.map (fun r => r.1.1)).sum)
    (hd1 : d ≤ y + (rs.map (fun r => r.1.2)).sum)
    (hs : rs.Pairwise Apart) (hf : ∀ a ∈ rs, Fits x y d a ∧ Sized b a.1) :
    ∃ ps, (expandPairs ps).Perm (rs.map Prod.fst) ∧ walk firstGap lastGap ((x : ℤ)-y) ps 0 := by
  by_cases hn : rs = []
  · subst rs
    simp only [List.map_nil, List.sum_nil] at hd0 hd1
    exact ⟨[], .refl _, by rw [walk]; omega⟩
  obtain ⟨a, ha, hax⟩ := packed (·.2.1) (·.1.1) d rs hn hs (fun _ _ h => h.1)
    (fun r hr => by obtain ⟨h, h'⟩ := hf r hr; unfold Fits at h; unfold Sized at h'; omega)
  obtain ⟨c, hc, hcy⟩ := packed (·.2.2) (·.1.2) d rs hn hs (fun _ _ h => h.2)
    (fun r hr => by obtain ⟨h, h'⟩ := hf r hr; unfold Fits at h; unfold Sized at h'; omega)
  obtain ⟨fa, sa⟩ := hf a ha
  obtain ⟨fc, sc⟩ := hf c hc
  unfold Fits at fa fc
  unfold Sized at sa sc
  have h0 : a.2.1 = x := by omega
  have h1 : c.2.2 = y := by omega
  have ha' : a.2.1 + a.1.1 = a.2.2 := by omega
  have hc' : c.2.2 + c.1.2 = c.2.1 := by omega
  have hne : c ≠ a := by intro h; subst c; omega
  have hp := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase (show c ∈ rs.erase a from (List.mem_erase_of_ne hne).mpr hc)).cons a)
  let tail := (rs.erase a).erase c
  have hlen : rs.length = tail.length + 2 := hp.length_eq
  obtain ⟨hg₀, hg₁⟩ := List.pairwise_cons.mp (hp.pairwise hs apart_symm)
  obtain ⟨hg₁, hg₂⟩ := List.pairwise_cons.mp hg₁
  have he := hg₀ c List.mem_cons_self
  unfold Apart at he
  have ht : a.2.2 = c.2.1 := by omega
  let u := c.2.1 + c.1.1
  let v := a.2.2 + a.1.2
  have hfit (r) (hr : r ∈ tail) : Fits u v d r ∧ Sized b r.1 := by
    obtain ⟨fr, sr⟩ := hf r (List.erase_subset (List.erase_subset hr))
    have h₀ := hg₀ r (List.mem_cons_of_mem _ hr)
    have h₁ := hg₁ r hr
    refine ⟨?_, sr⟩
    unfold Apart at h₀ h₁
    unfold Fits at fr ⊢
    unfold Sized at sr
    unfold u v
    omega
  rw [(hp.map (fun r => r.1.1)).sum_eq] at hd0
  rw [(hp.map (fun r => r.1.2)).sum_eq] at hd1
  simp only [List.map_cons, List.sum_cons] at hd0 hd1
  have g : u < v+b ∧ v < u+b := by unfold u v; omega
  obtain ⟨ps, hps, hw⟩ := peel hb tail u v d (by exact fc.2.2.1) (by exact fa.2.2.2.1) g
    (by unfold u tail; omega) (by unfold v tail; omega) hg₂ hfit
  refine ⟨(a.1,c.1) :: ps, ((hps.cons c.1).cons a.1).trans (hp.map Prod.fst).symm, ?_⟩
  rw [walk]
  refine ⟨by unfold firstGap; dsimp; omega, ?_⟩
  convert hw using 2
  simp only [lastGap, u, v]; omega
termination_by rs.length
decreasing_by exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_succ _) hp.length_eq.ge)

private theorem swaps_of_schedule {js : List Job} {b : ℕ} (hb : 0 < b)
    (hj : ∀ j ∈ js, Sized b j) (h : TwoProcessorNoWaitOpenShopFeasible (shop js)) : Swaps js := by
  obtain ⟨σ, ⟨hi, hdis, _, htime⟩, hnow⟩ := h
  let row (i : Ind js) : Row := (jobAt js i, σ 0 i, σ 1 i)
  let rs := List.ofFn row
  have hr : rs.map Prod.fst = js := by
    rw [show rs = List.ofFn row from rfl, List.map_ofFn]
    exact List.ext_getElem (by simp [shop]) (by intro i h1 h2; rw [List.getElem_ofFn]; rfl)
  have hh (p : Fin 2) (i j : Ind js) (h : i ≠ j) :
      σ p i + taskLength (shop js) p i ≤ σ p j ∨ σ p j + taskLength (shop js) p j ≤ σ p i := by
    rcases lt_or_gt_of_ne (show σ p i ≠ σ p j from fun e => h (hi p e)) with h | h
    · exact .inl (hdis p j i h)
    · exact .inr (hdis p i j h)
  have hs : rs.Pairwise Apart := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have h0 := hh 0 i j (ne_of_lt hij)
    have h1 := hh 1 i j (ne_of_lt hij)
    rw [(lengths js i).1, (lengths js j).1] at h0
    rw [(lengths js i).2, (lengths js j).2] at h1
    exact ⟨h0, h1⟩
  have hf : ∀ a ∈ rs, Fits 0 0 (shop js).2.2 a ∧ Sized b a.1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have h0 := htime 0 i
    have h1 := htime 1 i
    rw [(lengths js i).1] at h0
    rw [(lengths js i).2] at h1
    refine ⟨⟨Nat.zero_le _, Nat.zero_le _, h0, h1, ?_⟩, hj _ (List.getElem_mem _)⟩
    obtain ⟨p, q, hne, he⟩ := hnow i
    change Fin 2 at p q
    fin_cases p <;> fin_cases q
    · exact (hne rfl).elim
    · exact .inl ((congrArg (σ 0 i + ·) (lengths js i).1.symm).trans he.symm)
    · exact .inr ((congrArg (σ 1 i + ·) (lengths js i).2.symm).trans he.symm)
    · exact (hne rfl).elim
  have hx := min_le_left (js.map Prod.fst).sum (js.map Prod.snd).sum
  have hy := min_le_right (js.map Prod.fst).sum (js.map Prod.snd).sum
  obtain ⟨ps, hp, hw⟩ := peel hb rs 0 0 (shop js).2.2 (Nat.zero_le _) (Nat.zero_le _)
    (by omega) (by rw [Nat.zero_add]; exact hx.trans_eq (by rw [← hr, List.map_map]; rfl))
    (by rw [Nat.zero_add]; exact hy.trans_eq (by rw [← hr, List.map_map]; rfl)) hs hf
  rw [hr] at hp
  exact ⟨ps, hp, by simpa using hw⟩

/-! ### Job lengths for tiles and clock positions -/

private def stride (n : ℕ) := 2*n + 2
private def scale (n k : ℕ) := 64 * ((k+1) * stride n + 1)
private def piece (b : ℕ) (r : Tile) : Job :=
  (4*b + 64*r.2.1 + 8*r.1, b + 64*r.2.2 + r.1)
private def tick (b n k : ℕ) (r : ℕ × ℕ) : Job :=
  (b + 64*(if r.2+1 = k then 0 else (r.2+1) * stride n) + r.1,
   4*b + 64*(r.2 * stride n) + 8*r.1)
private def jobs (n : ℕ) (ts : List Tile) (w : List ℕ) : List Job :=
  let b := scale n w.length
  ts.map (piece b) ++ w.zipIdx.map (tick b n w.length)

private def Bounded (n : ℕ) (ts : List Tile) (w : List ℕ) : Prop :=
  (∀ a ∈ ts, a.1 < 6 ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n) ∧ ∀ c ∈ w, c < 6

private theorem size_jobs {n : ℕ} {ts : List Tile} {w : List ℕ} (hb : Bounded n ts w) :
    ∀ j ∈ jobs n ts w, Sized (scale n w.length) j := by
  intro j hj
  simp only [jobs, List.mem_append, List.mem_map] at hj
  have hn : n + 1 ≤ stride n := by unfold stride; omega
  have hk := Nat.mul_le_mul_right (stride n) (show 1 ≤ w.length+1 by omega)
  rw [one_mul] at hk
  rcases hj with ⟨a, ha, rfl⟩ | ⟨⟨c, i⟩, hi, rfl⟩
  · obtain ⟨hc, hu, hv⟩ := hb.1 a ha
    left
    simp only [piece, scale]
    omega
  · obtain ⟨_, hit, hci⟩ := List.mem_zipIdx hi
    have hc := hb.2 c (by rw [hci]; exact List.getElem_mem _)
    have hx := Nat.mul_le_mul_right (stride n) (show i+1 ≤ w.length+1 by omega)
    have hy := Nat.mul_le_mul_right (stride n) (show i ≤ w.length+1 by omega)
    right
    simp only [tick, scale]
    split <;> omega

private theorem swaps_of_tour {n : ℕ} {ts : List Tile} {w : List ℕ}
    (h : Tour ts w) : Swaps (jobs n ts w) := by
  obtain ⟨l, hl, rfl, hw⟩ := h
  let k := (l.map Prod.fst).length
  let b := scale n k
  have aux (xs : List Tile) (i v : ℕ) (hi : i + xs.length = k)
      (hx : walk (·.2.1) (·.2.2) v xs 0) :
      ∃ ps, (expandPairs ps).Perm (xs.map (piece b) ++
        ((xs.map Prod.fst).zipIdx i).map (tick b n k)) ∧
        walk firstGap lastGap
          ((64 * (if i = k then 0 else i * stride n) : ℕ) - (64*v : ℤ)) ps 0 := by
    induction xs generalizing i v with
    | nil =>
      simp only [walk] at hx
      simp only [List.length_nil, Nat.add_zero] at hi
      exact ⟨[], List.Perm.refl _, by simp [walk, hi, hx]⟩
    | cons a xs ih =>
      have hi' : i+1 + xs.length = k := by simp only [List.length_cons] at hi; omega
      have hik : i ≠ k := by omega
      obtain ⟨hv, hx⟩ := hx
      obtain ⟨ps, hp, hw⟩ := ih (i+1) _ hi' hx
      refine ⟨(piece b a, tick b n k (a.1, i)) :: ps, ?_, ?_⟩
      · simp only [expandPairs, List.flatMap_cons, List.cons_append, List.nil_append,
          List.map_cons, List.zipIdx_cons] at hp ⊢
        exact List.Perm.cons _ ((hp.cons _).trans List.perm_middle.symm)
      · rw [walk]
        constructor
        · simp only [firstGap, tick, piece, hik, ↓reduceIte, hv, Nat.cast_add, Nat.cast_mul,
            Nat.cast_ofNat]
          omega
        · convert hw using 2
          simp only [lastGap, tick, piece, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          omega
  obtain ⟨ps, hp, hw₀⟩ := aux l 0 0 (by simp [k]) hw
  refine ⟨ps, hp.trans ((hl.map _).append_right _), ?_⟩
  simpa using hw₀

private def stock (b n k i : ℕ) (ts : List Tile) (w : List ℕ) :=
  ts.map (piece b) ++ (w.zipIdx i).map (tick b n k)

private def gap (n k i v : ℕ) : ℤ :=
  ((64 * (if i = k then 0 else i * stride n) : ℕ) : ℤ) - 64*v

private def Ready (b : ℕ) (ps : List (Job × Job)) : Prop :=
  ∀ p qs, ps = p :: qs → 4 * b ≤ p.1.1

private theorem sizes {b n k i : ℕ} {ts : List Tile} {w : List ℕ}
    (hb : Bounded n ts w) (hk : i + w.length = k) (hs : b = scale n k) :
    b > 64*n+5 ∧ 64*(i * stride n) < b ∧
    (∀ a ∈ ts, (piece b a).2 ≤ b + 64*n + 5) ∧
    ∀ r ∈ w.zipIdx i, (tick b n k r).1 < 2*b ∧ b ≤ (tick b n k r).1 := by
  have hn : n+1 ≤ stride n := by unfold stride; omega
  have h := Nat.mul_le_mul_right (stride n) (show 1 ≤ k+1 by omega)
  rw [one_mul] at h
  have h' := Nat.mul_le_mul_right (stride n) (show i ≤ k+1 by omega)
  unfold scale at hs
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro a ha
    have := hb.1 a ha
    simp only [piece]; omega
  · rintro ⟨c,j⟩ hj
    obtain ⟨_, hj', hc⟩ := List.mem_zipIdx hj
    have h₀ := hb.2 c (by rw [hc]; exact List.getElem_mem _)
    have h₁ := Nat.mul_le_mul_right (stride n) (show j+1 ≤ k+1 by omega)
    simp only [tick]
    split <;> omega

private theorem read_pair {b n k i v c : ℕ} {ts : List Tile} {w : List ℕ} {p : Job × Job}
    (hb : Bounded n ts (c :: w)) (hk : i + (c :: w).length = k) (hs : b = scale n k)
    (hv : v ≤ n) (hp : p.1 ∈ stock b n k i ts (c :: w))
    (hq : p.2 ∈ stock b n k i ts (c :: w)) (hg : gap n k i v = firstGap p)
    (hd : i = 0 → 4 * b ≤ p.1.1) :
    ∃ a ∈ ts, p = (piece b a, tick b n k (c,i)) ∧ a.1 = c ∧ a.2.1 = v := by
  obtain ⟨hb₀, hb₁, ht, hu⟩ := sizes hb hk hs
  have hik : i ≠ k := by simp only [List.length_cons] at hk; omega
  simp only [gap, hik, ↓reduceIte, firstGap] at hg
  have hi : i = 0 ∨ stride n ≤ i * stride n := by
    by_cases h : i = 0
    · exact .inl h
    · exact .inr (by simpa using Nat.mul_le_mul_right (stride n) (show 1 ≤ i by omega))
  have hns : stride n = 2*n+2 := rfl
  obtain ⟨a, ha, he⟩ : ∃ a ∈ ts, piece b a = p.1 := by
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_map.mp h
    obtain ⟨r, hr, he⟩ := List.mem_map.mp h
    have hu' := hu r hr
    rw [he] at hu'
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      have ht' := ht a ha
      rw [he] at ht'
      omega
    · obtain ⟨q, _, he⟩ := List.mem_map.mp h
      rw [← he] at hg
      simp only [tick] at hg
      omega
  rw [← he] at hg
  rcases List.mem_append.mp hq with h | h
  · obtain ⟨a', ha', he'⟩ := List.mem_map.mp h
    have ht' := ht a' ha'
    rw [he'] at ht'
    simp only [piece] at hg
    omega
  obtain ⟨⟨d,j⟩, hj, he'⟩ := List.mem_map.mp h
  rw [← he'] at hg
  simp only [piece, tick] at hg
  have hc := hb.1 a ha
  obtain ⟨hij, _, hd'⟩ := List.mem_zipIdx hj
  have hd₀ := hb.2 d (by rw [hd']; exact List.getElem_mem _)
  have hji : j = i := by
    by_contra hne
    have := Nat.mul_le_mul_right (stride n) (show i+1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  subst j
  have hdc : d = c := by simpa using hd'
  subst d
  exact ⟨a, ha, Prod.ext he.symm he'.symm, by omega, by omega⟩

private theorem read_clock {b n k : ℕ} (hs : b = scale n k)
    (w : List ℕ) (ts : List Tile) (ps : List (Job × Job)) (i v : ℕ)
    (hb : Bounded n ts w) (hk : i + w.length = k) (hv : v ≤ n)
    (hp : (expandPairs ps).Perm (stock b n k i ts w))
    (hw : walk firstGap lastGap (gap n k i v) ps 0) (hd : i = 0 → Ready b ps) :
    ∃ l : List Tile, l.Perm ts ∧ l.map Prod.fst = w ∧ walk (·.2.1) (·.2.2) v l 0 := by
  induction w generalizing ts ps i v with
  | nil =>
    obtain ⟨hb₀, _, ht, _⟩ := sizes hb hk hs
    simp only [List.length_nil, Nat.add_zero] at hk
    simp only [stock, List.zipIdx_nil, List.map_nil, List.append_nil] at hp
    cases ps with
    | nil =>
      have ht' := hp.symm.eq_nil
      have : ts = [] := List.map_eq_nil_iff.mp ht'
      subst ts
      simp only [walk, gap, hk, ↓reduceIte] at hw
      exact ⟨[], .refl _, rfl, by rw [walk]; omega⟩
    | cons p ps =>
      obtain ⟨a, _, ha⟩ := List.mem_map.mp (hp.subset (show p.1 ∈ expandPairs (p :: ps) from
        List.mem_cons_self))
      obtain ⟨c, hc, he⟩ := List.mem_map.mp (hp.subset (show p.2 ∈ expandPairs (p :: ps) from
        List.mem_cons_of_mem _ List.mem_cons_self))
      have ht' := ht c hc
      rw [he] at ht'
      have hg := hw.1
      rw [firstGap, ← ha] at hg
      simp only [gap, hk, ↓reduceIte, piece] at hg
      omega
  | cons c w ih =>
    cases ps with
    | nil =>
      have := hp.symm.eq_nil
      simp [stock] at this
    | cons p ps =>
      obtain ⟨a, ha, rfl, hc, hv'⟩ := read_pair hb hk hs hv (p := p)
        (hp.subset List.mem_cons_self) (hp.subset (List.mem_cons_of_mem _ List.mem_cons_self))
        hw.1 (fun h => hd h p ps rfl)
      have he := (List.perm_cons_erase ha).map (piece b)
      rw [List.map_cons] at he
      simp only [stock, List.zipIdx_cons, List.map_cons] at hp
      have hp' := (hp.trans (he.append_right _)).cons_inv.trans List.perm_middle
      have hw' : gap n k (i+1) a.2.2 = lastGap (piece b a, tick b n k (c,i)) := by
        simp only [gap, lastGap, tick, piece, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        omega
      obtain ⟨l, hl, hy, ht⟩ := ih (ts.erase a) ps (i+1) a.2.2
        ⟨fun z hz => hb.1 z (List.erase_subset hz), fun d h => hb.2 d (List.mem_cons_of_mem _ h)⟩
        (by simp only [List.length_cons] at hk; omega) (hb.1 a ha).2.2 hp'.cons_inv
        (by rw [hw']; exact hw.2) (by omega)
      exact ⟨a :: l, (hl.cons _).trans (List.perm_cons_erase ha).symm,
        by simp [hc, hy], hv'.symm, ht⟩

private def small (b : ℕ) (j : Job) := decide (j.1 < b+6)

private theorem single_small {n : ℕ} {ts : List Tile} {w : List ℕ} :
    ((jobs n ts w).filter (small (scale n w.length))).length ≤ 1 := by
  let b := scale n w.length
  have hb : b ≥ 64 := by unfold b scale; omega
  have ht : ((ts.map (piece b)).filter (small b)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hm
    obtain ⟨h, hx⟩ := List.mem_filter.mp hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    have ha : (piece b a).1 < b+6 := of_decide_eq_true hx
    simp only [piece] at ha
    omega
  have hu (l : List ℕ) (i : ℕ) (hi : i + l.length = w.length) :
      (((l.zipIdx i).map (tick b n w.length)).filter (small b)).length ≤ 1 := by
    induction l generalizing i with
    | nil => simp
    | cons c l ih =>
      rw [List.zipIdx_cons, List.map_cons]
      by_cases hl : l = []
      · subst l; exact (List.length_filter_le _ _).trans (by simp)
      have hn : i+1 ≠ w.length := by
        simp only [List.length_cons] at hi
        have := List.length_pos_of_ne_nil hl
        omega
      have h₁ : small b (tick b n w.length (c,i)) = false := by
        have hm := Nat.mul_le_mul_right (stride n) (show 1 ≤ i+1 by omega)
        rw [one_mul] at hm
        have : stride n = 2*n + 2 := rfl
        simp only [small, tick, hn, ↓reduceIte, decide_eq_false_iff_not]
        omega
      rw [List.filter_cons_of_neg (by simp [h₁])]
      exact ih _ (by simp only [List.length_cons] at hi; omega)
  change ((ts.map (piece b) ++ w.zipIdx.map (tick b n w.length)).filter (small b)).length ≤ 1
  rw [List.filter_append, ht, List.nil_append]
  exact hu w 0 (by simp)

private theorem flip_walk {ps : List (Job × Job)} {x y : ℤ}
    (hw : walk firstGap lastGap x ps y) :
    walk firstGap lastGap (-y) (ps.reverse.map Prod.swap) (-x) := by
  induction ps generalizing x with
  | nil => simp only [walk] at hw; subst x; rfl
  | cons p ps ih =>
    obtain ⟨rfl, h⟩ := hw
    rw [List.reverse_cons, List.map_append]
    exact walk_append (ih h) (by simp [walk, firstGap, lastGap, neg_sub])

private theorem bad_head {n : ℕ} {ts : List Tile} {w : List ℕ} {ps : List (Job × Job)}
    (hb : Bounded n ts w) (hp : (expandPairs ps).Perm (jobs n ts w))
    (hw : walk firstGap lastGap 0 ps 0) (hd : ¬Ready (scale n w.length) ps) :
    ∃ a l, expandPairs ps = a :: l ∧ small (scale n w.length) a = true := by
  unfold Ready at hd
  push Not at hd
  obtain ⟨p, qs, rfl, h⟩ := hd
  refine ⟨p.1, p.2 :: expandPairs qs, rfl, ?_⟩
  obtain ⟨_, _, ht, _⟩ := sizes hb (i := 0) (Nat.zero_add _) rfl
  have he := hw.1
  unfold firstGap at he
  have hm : p.1 ∈ jobs n ts w := hp.subset List.mem_cons_self
  have hm' : p.2 ∈ jobs n ts w := hp.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases List.mem_append.mp hm' with h' | h'
  · obtain ⟨a, ha, ha'⟩ := List.mem_map.mp h'
    have ht' := ht a ha
    rw [ha'] at ht'
    rcases List.mem_append.mp hm with h'' | h''
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp h''
      rw [← hu] at h; simp only [piece] at h; omega
    obtain ⟨⟨d,j⟩, hj, hj'⟩ := List.mem_map.mp h''
    have hc := hb.2 d (by rw [(List.mem_zipIdx hj).2.2]; exact List.getElem_mem _)
    have hm := Nat.mul_le_mul_right (stride n) (show 1 ≤ j+1 by omega)
    rw [one_mul] at hm
    have : stride n = 2*n + 2 := rfl
    rw [← hj'] at he ⊢
    simp only [small, tick, decide_eq_true_eq] at he ⊢
    split at he <;> split <;> omega
  · obtain ⟨r, _, hu⟩ := List.mem_map.mp h'
    rw [← hu] at he
    simp only [tick] at he; omega

private theorem tour_of_swaps {n : ℕ} {ts : List Tile} {w : List ℕ}
    (hb : Bounded n ts w) (h : Swaps (jobs n ts w)) : Tour ts w := by
  obtain ⟨ps, hp, hw⟩ := h
  let b := scale n w.length
  have go (qs : List (Job × Job)) (hq : (expandPairs qs).Perm (jobs n ts w))
      (hh : walk firstGap lastGap 0 qs 0) (hr : Ready b qs) : Tour ts w := by
    exact read_clock (b := b) (k := w.length) rfl w ts qs 0 0 hb (Nat.zero_add _)
      (Nat.zero_le _) hq (by simpa [gap] using hh) (fun _ => hr)
  by_cases hd : Ready b ps
  · exact go ps hp hw hd
  let qs := ps.reverse.map Prod.swap
  have he : expandPairs qs = (expandPairs ps).reverse := by
    simp only [qs, expandPairs, List.flatMap_map, List.reverse_flatMap]
    rfl
  have hq : (expandPairs qs).Perm (jobs n ts w) := by
    rw [he]; exact (List.reverse_perm _).trans hp
  have hh : walk firstGap lastGap 0 qs 0 := by simpa [qs] using flip_walk hw
  apply go qs hq hh
  by_contra hn
  obtain ⟨a, l, hl, ha⟩ := bad_head hb hp hw hd
  obtain ⟨c, r, hr, hc⟩ := bad_head hb hq hh hn
  have hlen : ((expandPairs ps).filter (small b)).length ≤ 1 :=
    ((hp.filter (small b)).length_eq).trans_le single_small
  rw [he, hl, List.reverse_cons] at hr
  rw [hl, List.filter_cons_of_pos ha] at hlen
  have hne : l ≠ [] := by
    intro hnil
    cases ps with
    | nil => simp [expandPairs] at hl
    | cons p ps => simp [expandPairs, hnil] at hl
  have hm : c ∈ l.reverse := by
    cases e : l.reverse with
    | nil => exact False.elim (hne (by simpa using congrArg List.reverse e))
    | cons x xs =>
      rw [e, List.cons_append] at hr
      exact List.mem_cons.mpr (.inl (List.cons.inj hr).1.symm)
  have hc' : c ∈ l.filter (small (scale n w.length)) :=
    List.mem_filter.mpr ⟨List.mem_reverse.mp hm, hc⟩
  have := List.length_pos_of_mem hc'
  rw [List.length_cons] at hlen
  omega

private def gadget (s t n : ℕ) (es : Edges) := shop (jobs n (tiles s t n es) (pattern n es.length))

private theorem bounds {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : Bounded n (tiles s t n es) (pattern n es.length) := by
  constructor
  · intro a ha
    simp only [tiles, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | rfl | (((⟨i, hi, rfl⟩ | ⟨e, hh, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · dsimp; omega
    · dsimp; omega
    · unfold visits; dsimp; omega
    · have := he e hh
      simp only [arcTile]; omega
    · simp only [enter]
      rcases hi with rfl | ⟨e, h, rfl⟩
      · omega
      · have := he e h; omega
    · simp only [leave]
      rcases hi with rfl | ⟨e, h, rfl⟩
      · omega
      · have := he e h; omega
  · intro c hc
    simp only [pattern, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | (((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> omega

private theorem wellFormed (s t n : ℕ) (es : Edges) : WellFormed (gadget s t n es) := by
  refine ⟨⟨show 0 < 2 by decide, ?_, ?_⟩, rfl⟩
  · intro j hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
    rfl
  · simp only [gadget, shop, jobs, tiles, List.map_cons, List.cons_append, List.sum_cons,
      piece, scale, lt_min_iff]
    omega

private theorem gadget_correct {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    hamPathDec (Path.encodeP s t n es) =
      twoProcessorNoWaitOpenShopDec (bitEncode (gadget s t n es)) := by
  have hb := bounds hs ht he
  have hz : 0 < scale n (pattern n es.length).length := by unfold scale; omega
  have hj := size_jobs hb
  rw [Bool.eq_iff_iff, hamPathDec_encodeP, twoProcessorNoWaitOpenShopDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed, true_and]
  exact ⟨fun ⟨_, hp⟩ => schedule_of_swaps hj (swaps_of_tour (tour_of_path hp)),
    fun h => path_of_tour (tour_of_swaps hb (swaps_of_schedule hz hj h))⟩

/-! ### Bit-string encodings and polynomial time -/

private abbrev Input := Bits × Bits × Bits × List (Bits × Bits)
private def unaryInput (s t n : ℕ) (es : Edges) : Input :=
  (List.replicate s true, List.replicate t true, List.replicate n true,
    es.map fun e => (List.replicate e.1 true, List.replicate e.2 true))

private def translate (x : Input) : OpenShopSchedulingInstance :=
  gadget x.1.length x.2.1.length x.2.2.1.length (x.2.2.2.map fun e => (e.1.length, e.2.length))

private def reframeStep (q : Fin 5) (b : Bool) : Fin 5 × Bits :=
  if q < 3 then
    if b then (q, [true,true,true,true,true,false]) else (q+1, [false])
  else if q = 3 then
    if b then (3, [true,true,true,true,true,true,true,true,true,true,true,false])
    else (4, [true,false])
  else if b then (4, [true,true,true,true,true,false]) else (3, [false])

private def reframe : Bits → Bits := StreamScan.scan reframeStep (fun _ => []) 0

private abbrev scan := StreamScan.scan reframeStep (fun _ => [])
private abbrev ones (i : ℕ) := List.replicate i true

private theorem scan_head (q : Fin 5) (hq : q < 3) (i : ℕ) (x : Bits) :
    scan q (ones i ++ false :: x) = delimit (bitEncode (ones i)) ++ scan (q+1) x := by
  induction i with
  | zero => simp [ones, scan, StreamScan.scan, reframeStep, hq, PolyRaw.encode_nil, delimit]
  | succ i ih =>
    rw [show ones (i+1) = true :: ones i by rw [ones, List.replicate_succ],
      List.cons_append, scan, StreamScan.scan]
    simp only [reframeStep, hq, ↓reduceIte]
    exact congrArg ([true,true,true,true,true,false] ++ ·) ih

private theorem scan_edge (u v : ℕ) (x : Bits) :
    scan 3 (ones u ++ false :: (ones v ++ false :: x)) =
      delimit (bitEncode (ones u, ones v)) ++ scan 3 x := by
  induction u with
  | zero =>
    have hv : scan 4 (ones v ++ false :: x) = delimit (bitEncode (ones v)) ++ scan 3 x := by
      induction v with
      | zero => rfl
      | succ v ih =>
        rw [show ones (v+1) = true :: ones v by rw [ones, List.replicate_succ]]
        exact congrArg ([true,true,true,true,true,false] ++ ·) ih
    exact congrArg ([true,false] ++ ·) hv
  | succ u ih =>
    rw [show ones (u+1) = true :: ones u by rw [ones, List.replicate_succ]]
    exact congrArg ([true,true,true,true,true,true,true,true,true,true,true,false] ++ ·) ih

private theorem reframe_spec (s t n : ℕ) (es : Edges) :
    reframe (Path.encodeP s t n es) = bitEncode (unaryInput s t n es) := by
  have he : scan 3 (es.flatMap fun e => ones e.1 ++ false :: (ones e.2 ++ [false])) =
      bitEncode (es.map fun e => (ones e.1, ones e.2)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        scan_edge, ih, List.map_cons, PolyRaw.encode_cons]
  change scan 0 (ones s ++ false :: (ones t ++ false :: (ones n ++ false ::
    es.flatMap fun e => ones e.1 ++ false :: (ones e.2 ++ [false])))) = _
  rw [scan_head 0 (by decide)]
  change _ ++ scan 1 _ = _
  rw [scan_head 1 (by decide)]
  change _ ++ (_ ++ scan 2 _) = _
  rw [scan_head 2 (by decide)]
  change _ ++ (_ ++ (_ ++ scan 3 _)) = _
  rw [he]
  rfl

open PolyRaw in
private theorem sum_poly : PolyRaw (fun l : List ℕ => l.sum) := by
  have sz (c : ℕ) (l : List ℕ) : (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have hadd : (c + a).size ≤ c.size + a.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have hc := (Nat.lt_size_self c).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right c.size a.size))
        have ha := (Nat.lt_size_self a).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left a.size c.size))
        omega
      have := ih (c+a)
      rw [List.foldl_cons, encode_cons, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      omega
  have h := foldl (natAdd (α := ℕ × ℕ) fst snd) Polynomial.X (fun c l => by
    simp only [Polynomial.eval_X, encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact (sz c l).trans (by omega))
  exact ((pair (const (0 : ℕ)) PolyRaw.id).comp h).congr fun _ => List.sum_eq_foldl.symm

open PolyRaw in
private theorem shop_poly : PolyRaw shop := by
  have hu := (listMap (f := fun (_ : List Job) (j : Job) => j.1) PolyRaw.id snd_fst).comp sum_poly
  have hv := (listMap (f := fun (_ : List Job) (j : Job) => j.2) PolyRaw.id snd_snd).comp sum_poly
  have hd := hu.natSub (hu.natSub hv)
  refine (pair (const (2 : ℕ)) (pair
    (listMap (f := fun (_ : List Job) (j : Job) => [j.1, j.2]) PolyRaw.id
      (cons snd_fst (singleton snd_snd))) hd)).congr ?_
  intro js
  have hmin (u v : ℕ) : u - (u - v) = min u v := by omega
  exact congrArg (fun d => (2, js.map (fun j => [j.1, j.2]), d))
    (hmin (js.map Prod.fst).sum (js.map Prod.snd).sum)

open PolyRaw in
private theorem piece_poly : PolyRaw (fun p : ℕ × Tile => piece p.1 p.2) := by
  exact pair
    (((natMul (const 4) fst).natAdd (natMul (const 64) (snd_snd.comp fst))).natAdd
      (natMul (const 8) snd_fst))
    ((fst.natAdd (natMul (const 64) (snd_snd.comp snd))).natAdd snd_fst)

open PolyRaw in
private theorem tick_poly : PolyRaw (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
    tick p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let X := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
  have hb : PolyRaw (fun p : X => p.1.1) := fst.comp fst
  have hs : PolyRaw (fun p : X => stride p.1.2.1) :=
    (natMul (const 2) (fst.comp snd_fst)).natAdd (const 2)
  have hi : PolyRaw (fun p : X => p.2.2+1) := snd_snd.comp succ
  have hk : PolyRaw (fun p : X => p.1.2.2) := fst.comp snd_snd
  have h := PolyRaw.ite ((hi.pair hk).comp natEq) (const 0) (hi.natMul hs)
  simp only [decide_eq_true_eq] at h
  exact pair ((hb.natAdd (natMul (const 64) h)).natAdd snd_fst)
    (((natMul (const 4) hb).natAdd (natMul (const 64) (snd_snd.natMul hs))).natAdd
      (natMul (const 8) snd_fst))

open PolyRaw in
private theorem jobs_poly : PolyRaw (fun p : ℕ × List Tile × List ℕ => jobs p.1 p.2.1 p.2.2) := by
  let X := ℕ × List Tile × List ℕ
  have hk : PolyRaw (fun p : X => p.2.2.length) := snd_snd.comp PolyRaw.length
  have hs : PolyRaw (fun p : X => stride p.1) := (natMul (const 2) fst).natAdd (const 2)
  have hb := natMul (const 64) (((hk.comp succ).natMul hs).comp succ)
  have h1 := listMap (f := fun (p : X) t => piece (scale p.1 p.2.2.length) t)
    (snd_fst (β := ℕ) (γ := List Tile) (δ := List ℕ))
    (((fst.comp hb).pair snd).comp piece_poly)
  have h2 := listMap (f := fun (p : X) r => tick (scale p.1 p.2.2.length) p.1 p.2.2.length r)
    ((snd_snd (β := ℕ) (γ := List Tile) (δ := List ℕ)).comp zipIdx)
    (((fst.comp (hb.pair (fst.pair hk))).pair snd).comp tick_poly)
  exact h1.append h2

open PolyRaw in
private theorem translate_poly : PolyRaw translate := by
  have hs : PolyRaw (fun x : Input => x.1.length) := fst.comp PolyRaw.length
  have ht : PolyRaw (fun x : Input => x.2.1.length) := snd_fst.comp PolyRaw.length
  have hv : PolyRaw (fun x : Input => x.2.2.1) := snd_snd.comp fst
  have hn := hv.comp PolyRaw.length
  have he : PolyRaw (fun x : Input => x.2.2.2.map fun e => (e.1.length, e.2.length)) :=
    listMap (f := fun _ (e : Bits × Bits) => (e.1.length, e.2.length)) (snd_snd.comp snd)
      ((snd_fst.comp PolyRaw.length).pair (snd_snd.comp PolyRaw.length))
  have hm := he.comp PolyRaw.length
  have hr := hv.comp rangeLength
  have hts : PolyRaw (fun x : Input => tiles x.1.length x.2.1.length x.2.2.1.length
      (x.2.2.2.map fun e => (e.1.length, e.2.length))) := by
    have hvi := listMap (f := fun _ => visits) hr
      (pair (const 1) ((snd.comp succ).pair (snd.comp succ)))
    have ha := listMap (f := fun _ => arcTile) he
      (pair (const 2) ((snd_fst.comp succ).pair (snd_snd.comp succ)))
    have hu := listMap (f := fun _ => enter) (ht.cons (listMap (f := fun _ => Prod.fst) he snd_fst))
      (pair (const 4) ((const 0).pair (snd.comp succ)))
    have hw := listMap (f := fun _ => leave) (hs.cons (listMap (f := fun _ => Prod.snd) he snd_snd))
      (pair (const 5) ((snd.comp succ).pair (const 0)))
    exact cons ((const 0).pair ((const 0).pair (hs.comp succ)))
      (cons ((const 3).pair ((ht.comp succ).pair (const 0)))
        (((hvi.append ha).append hu).append hw))
  have hw : PolyRaw (fun x : Input => pattern x.2.2.1.length
      (x.2.2.2.map fun e => (e.1.length, e.2.length)).length) := by
    have h1 := (PolyRaw.length (α := Bool)).natSub (const 1)
    have r1 := h1.range Polynomial.X (fun l => by
      rw [Polynomial.eval_X]; exact (Nat.sub_le _ _).trans (length_le_encode_list _))
    have h2 := ((PolyRaw.length (α := ℕ × ℕ)).comp succ)
    have r2 := (natSub (snd.comp h2) (fst.comp (PolyRaw.length (α := Bool)))).range
      (Polynomial.X + 1) (fun p => by
        have := length_le_encode_list p.2
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, encode_prod,
          List.length_append]; omega)
    exact cons (const 0) ((((listFlatMap (f := fun _ _ => [1, 2]) (hv.comp r1) (const _)).append
      (const [1, 3])).append (listFlatMap (f := fun _ _ => [4, 2, 5])
        ((hv.pair he).comp r2) (const _))).append
        (listFlatMap (f := fun _ _ => [4, 5]) hr (const _)))
  exact ((hn.pair (hts.pair hw)).comp jobs_poly).comp shop_poly

private noncomputable def reduce (x : Bits) : Bits :=
  translate_poly.choose (reframe (reduceHam x))

private theorem reduce_poly : IsPolyTime reduce := by
  exact (isPolyTime_reduceHam.comp (StreamScan.polyScan reframeStep (fun _ => []) 0)).comp
    translate_poly.choose_spec.1

private theorem ham_range (x : Bits) : ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧
    s < n ∧ t < n ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, rfl, ?_, Nat.lt_succ_self _, ?_⟩
    · simp [hpT]
    · intro e h
      have := EmitHam.hamEdges_bound φ e h
      omega
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, by simp⟩

private theorem reduce_correct (x : Bits) : Cslib.CookLevin.satDec x =
    twoProcessorNoWaitOpenShopDec (reduce x) := by
  obtain ⟨s, t, n, es, hx, hs, ht, he⟩ := ham_range x
  rw [satDec_eq_hamPathDec_reduceHam, reduce, hx, reframe_spec, translate_poly.choose_spec.2]
  simpa [translate, unaryInput, Function.comp_def] using gadget_correct hs ht he

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT OPEN-SHOP SCHEDULING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16]; Sahni and Cho (1979). -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitOpenShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitOpenShopDec :=
  ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShop
