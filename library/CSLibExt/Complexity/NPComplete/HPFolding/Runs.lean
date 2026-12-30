/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Caps
import Mathlib.Tactic

/-!
# Indices of the long runs in the folding string
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice

structure Band (s : List Bool) (m lo hi : ℕ) (gs : List ℕ) where
  cut : ℕ → ℕ
  init : cut 0 = lo
  stop : cut gs.length = hi
  step : ∀ i, i < gs.length → cut (i + 1) = cut i + gs.getD i 2 + (m + 1)
  pos : ∀ i, i < gs.length → 2 ≤ gs.getD i 2
  glue : ∀ i, i ≤ gs.length → s.getD (cut i) false = false
  before : ∀ i, i < gs.length → s.getD (cut i + gs.getD i 2 - 1) false = false
  ink : ∀ i, i < gs.length → ∀ j, j ≤ m → s.getD (cut i + gs.getD i 2 + j) false = true

theorem band (d : Data) (m : ℕ) (hw : d.width = m + 1) (pre post : List Bool)
    (gs : List ℕ) (hp : ∀ n ∈ gs, 2 ≤ n) :
    Nonempty (Band (pre ++ d.body gs ++ (false :: post)) m pre.length
      (pre.length + (d.body gs).length) gs) := by
  let s := pre ++ d.body gs ++ (false :: post)
  let cut (i : ℕ) := pre.length + (d.body (gs.take i)).length
  have block (i : ℕ) (hi : i < gs.length) :
      2 ≤ gs.getD i 2 ∧ cut (i + 1) = cut i + gs.getD i 2 + (m + 1) ∧
      (∀ j, j < gs.getD i 2 → s.getD (cut i + j) false = false) ∧
      ∀ j, j ≤ m → s.getD (cut i + gs.getD i 2 + j) false = true := by
    have hget : gs.getD i 2 = gs[i] := by simp only [List.getD, List.getElem?_eq_getElem hi]; rfl
    rw [hget]
    have he : gs.take (i + 1) = gs.take i ++ [gs[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    let l := pre ++ d.body (gs.take i)
    let r := d.body (gs.drop (i + 1)) ++ (false :: post)
    have llen : cut i = l.length := (List.length_append).symm
    have hs : s = l ++ (List.replicate gs[i] false ++ (List.replicate (m+1) true ++ r)) := by
      have e : d.body gs = d.body (gs.take i) ++
          (List.replicate gs[i] false ++ List.replicate d.width true) ++
          d.body (gs.drop (i+1)) := by
        conv => lhs; rw [← List.take_append_drop (i+1) gs, he]
        simp only [Data.body, List.flatMap_append, List.flatMap_singleton]
      unfold s l r
      rw [e, hw]
      simp only [List.append_assoc]
    refine ⟨hp _ (List.getElem_mem hi), ?_, ?_, ?_⟩
    · simp only [cut, he, Data.body, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.length_replicate, hw, add_assoc]
    · intro j hj
      rw [hs, llen]
      simp only [List.getD, List.getElem?_append_right (Nat.le_add_right l.length j),
        Nat.add_sub_cancel_left, List.getElem?_append_left
          (show j < (List.replicate gs[i] false).length
          by simpa using hj), List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some]
    · intro j hj
      rw [hs, llen, add_assoc]
      have hlen : (List.replicate gs[i] false).length ≤ gs[i] + j := by simp
      have hlt : j < (List.replicate (m + 1) true).length := by simp; omega
      simp only [List.getD, List.getElem?_append_right (Nat.le_add_right l.length (gs[i] + j)),
        Nat.add_sub_cancel_left, List.getElem?_append_right hlen, List.length_replicate,
        List.getElem?_append_left hlt, List.getElem?_replicate, show j < m + 1 by omega,
        ↓reduceIte, Option.getD_some]
  have endpos : cut gs.length = pre.length + (d.body gs).length := by simp [cut]
  refine ⟨⟨cut, by simp [cut, Data.body], endpos, fun i hi => (block i hi).2.1,
    fun i hi => (block i hi).1, ?_, ?_, fun i hi => (block i hi).2.2.2⟩⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | h
    · rw [endpos, ← List.length_append]
      simp [List.getD]
    · simpa only [add_zero] using (block i h).2.2.1 0 (by have := (block i h).1; omega)
  · intro i hi
    have := (block i hi).1
    rw [show cut i + gs.getD i 2 - 1 = cut i + (gs.getD i 2 - 1) by omega]
    exact (block i hi).2.2.1 _ (by omega)

structure Sections (d : Data) (m : ℕ) {s : List Bool} (t : Trace m s) where
  b : ℕ
  last : ℕ
  sep : 1 + m + 4 < b
  space : b + m + 5 ≤ last
  hlast : last < s.length
  walls : Band s m (1 + m + 5) (b - 2) d.frame
  rows : Band s m (b + m + 5) last d.payload
  caps : Axes t 1 b
  top : s.getD (1 + m + 4) false = true
  bottom : s.getD b false = true
  before : s.getD (b - 1) false = false

theorem sections {d : Data} {m : ℕ} (hw : d.width = m + 1) (t : Trace m d.chain) :
    Nonempty (Sections d m t) := by
  have hm : 4 ≤ m := by have := (dimensions d).minWidth; omega
  have hcap : d.cap.length = m + 5 := by simp [Data.cap]; omega
  let pre := [false] ++ d.cap
  let mid := pre ++ d.body d.frame ++ [false, false]
  let b := mid.length
  let right := mid ++ d.cap
  let last := right.length + (d.body d.payload).length
  have hp : pre.length = 1 + m + 5 := by simp [pre, hcap]; omega
  have hb : b = pre.length + (d.body d.frame).length + 2 := by simp [b, mid]
  have hr : right.length = b + m + 5 := by
    unfold right b
    rw [List.length_append, hcap]; omega
  have es : d.chain = right ++ d.body d.payload ++ [false] := rfl
  have hl : last + 1 = d.chain.length := by rw [es]; simp [last, add_assoc]
  have hspace : b + m + 5 ≤ last := by unfold last; omega
  have ew : d.chain = pre ++ d.body d.frame ++
      (false :: false :: (d.cap ++ d.body d.payload ++ [false])) := by
    simp only [Data.chain, pre, List.append_assoc, List.cons_append, List.nil_append]
  have hwalls : Nonempty (Band d.chain m (1 + m + 5) (b - 2) d.frame) := by
    rw [ew, ← hp, show b - 2 = pre.length + (d.body d.frame).length by omega]
    exact band d m hw _ _ _ (fun k hk => (dimensions d).positive _ (List.mem_append_left _ hk))
  have hrows : Nonempty (Band d.chain m (b + m + 5) last d.payload) := by
    rw [es, ← hr]
    exact band d m hw _ _ _ (fun k hk => (dimensions d).positive _ (List.mem_append_right _ hk))
  obtain ⟨w⟩ := hwalls
  obtain ⟨r⟩ := hrows
  have before : d.chain.getD (b - 1) false = false := by
    rw [ew, show b - 1 = (pre ++ d.body d.frame).length + 1 by rw [List.length_append]; omega]
    simp only [List.getD, List.getElem?_append_right (Nat.le_add_right _ 1),
      Nat.add_sub_cancel_left]
    rfl
  have cap (a : ℕ) (ha : 0 < a) (l u : List Bool) (el : l.length = a)
      (eq : d.chain = l ++ d.cap ++ u) (ht : a + m + 5 < d.chain.length)
      (he₁ : d.chain.getD (a - 1) false = false) (he₂ : d.chain.getD (a + m + 5) false = false) :
      CapSide t a ∧ d.chain.getD a false = true ∧ d.chain.getD (a + m + 4) false = true := by
    have get (i : ℕ) (hi : i < m + 5) : d.chain.getD (a + i) false = d.cap.getD i false := by
      rw [eq, List.append_assoc]
      simp only [List.getD, List.getElem?_append_right (show l.length ≤ a + i by omega),
        show a + i - l.length = i by omega, List.getElem?_append_left
          (show i < d.cap.length by omega)]
    have first : d.chain.getD a false = true := (get 0 (by omega)).trans (by rfl)
    have segment (j : ℕ) (hj : j < m - 1) : d.chain.getD (a + (3 + j)) false = true := by
      rw [get _ (by omega)]
      have h : j < (List.replicate (d.width - 2) true).length := by
        simp only [List.length_replicate]; omega
      rw [Data.cap, List.append_assoc, add_comm 3 j]
      simp only [List.cons_append, List.nil_append, List.getD,
        List.getElem?_cons_succ, List.getElem?_append_left h, List.getElem?_replicate,
        show j < d.width - 2 by omega, ↓reduceIte, Option.getD_some]
    have tail (j : ℕ) (hj : j ≤ 2) : d.chain.getD (a + m + 2 + j) false =
        [false,false,true].getD j false := by
      rw [show a + m + 2 + j = a + (m + 2 + j) by omega, get _ (by omega), Data.cap]
      let x := [true,false,false] ++ List.replicate (d.width - 2) true
      have hx : x.length = m + 2 := by simp [x]; omega
      change (x ++ [false,false,true]).getD (m + 2 + j) false = _
      simp only [List.getD, List.getElem?_append_right (show x.length ≤ m + 2 + j by omega),
        show m + 2 + j - x.length = j by omega]
    have e : d.chain.getD (a + m + 4) false = true := tail 2 (by omega)
    refine ⟨capSide t hm _ ha ht he₁ first (get 1 (by omega)) (get 2 (by omega)) ?_
      (tail 0 (by omega)) (tail 1 (by omega)) e he₂, first, e⟩
    intro j j₁ j₂
    simpa only [show a + (3 + (j - (a + 3))) = j by omega] using
      segment (j - (a + 3)) (by omega)
  have hw₀ := w.glue 0 (Nat.zero_le _)
  rw [w.init] at hw₀
  have hr₀ := r.glue 0 (Nat.zero_le _)
  rw [r.init] at hr₀
  obtain ⟨ca, -, htop⟩ := cap 1 (by omega) [false]
    (d.body d.frame ++ [false,false] ++ d.cap ++ d.body d.payload ++ [false]) rfl
    (by simp only [Data.chain, List.append_assoc]) (by omega) rfl hw₀
  obtain ⟨cb, hbottom, -⟩ := cap b (by omega) mid (d.body d.payload ++ [false]) rfl
    (by rw [es]; unfold right; simp only [List.append_assoc]) (by omega) before hr₀
  obtain ⟨ax⟩ := axes ca cb (by omega)
  exact ⟨⟨b, last, by omega, hspace, by omega, w, r, ax, htop, hbottom, before⟩⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
