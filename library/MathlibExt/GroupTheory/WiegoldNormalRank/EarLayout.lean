/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.BoundaryCircuits
public import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingEars

/-!
# Expanding a colored face at an ear

Dart names distinguish equal syllables. Splitting the letter at `x` into `a` and `c` inserts the
new dart `y` immediately after `x` in its old face. The opposite-color unit `z` bounds a new
one-syllable face. The new matching pairs the junctures immediately before `z` and `y`.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm

variable {D A : Type*} [DecidableEq D] [Group A]

/-- All syllables on a nonempty polygon lie on one side and multiply to one on that side. -/
@[expose] public def ColorFlat (lab : D → Syllable A) (f : List D) : Prop :=
  f ≠ [] ∧ (∃ b, ∀ d ∈ f, (lab d).1 = b) ∧ (f.map (fun d ↦ (lab d).2)).prod = 1

/-- An occurrence-labelled neutral-ear diagram. Chords pair successive-letter junctures;
following a syllable and then the chord at its end gives the successor around its face. -/
public structure EarLayout (lab : D → Syllable A) (l : List D) (arcs : List (Band D))
    (faces : List (List D)) : Prop where
  /-- Each juncture belongs to exactly one arc when `l` has distinct darts. -/
  cover : (arcs.flatMap ends).Perm l
  /-- Every original syllable occurs in exactly one polygon. -/
  partition : faces.flatten.Perm l
  /-- Every polygon is flat and monochromatic. -/
  flat (f : List D) : f ∈ faces → ColorFlat lab f
  /-- The endpoints of an arc start syllables of opposite colors. -/
  opposite (e : Band D) : e ∈ arcs → (lab e.1.1).1 ≠ (lab e.1.2).1
  /-- The pairing and the perimeter determine the actual face circuits. -/
  successor : facePerm faces = pairing arcs * l.formPerm
  /-- The pieces and the cuts have the counts of a disk cut along disjoint arcs. -/
  count : faces.length = arcs.length + 1

omit [DecidableEq D] in
private theorem rotate_before (u v : List D) (x : D) :
    (u ++ x :: v).IsRotated ((v ++ u) ++ [x]) := by
  simpa only [List.append_assoc, List.singleton_append] using
    (List.isRotated_append (l := u ++ [x]) (l' := v))

private theorem insert_perm (x z : D) (l : List D) (hn : (x :: z :: l).Nodup) :
    (x :: z :: l).formPerm = (x :: l).formPerm * swap x z := by
  have hr : (x :: z :: l).IsRotated (l ++ [x, z]) := List.isRotated_append (l := [x, z])
  have ho : (x :: l).Nodup := List.nodup_cons.mpr ⟨fun h ↦ hn.notMem (List.mem_cons_of_mem _ h),
    hn.of_cons.of_cons⟩
  rw [List.formPerm_eq_of_isRotated hn hr, List.formPerm_append_pair,
    List.formPerm_eq_of_isRotated ho List.IsRotated.cons_append_singleton]

private theorem grow_perimeter (x z y : D) (l : List D) (hn : (x :: z :: y :: l).Nodup) :
    (x :: z :: y :: l).formPerm = (x :: l).formPerm * swap x y * swap x z := by
  rw [insert_perm x z _ hn, insert_perm x y]
  exact List.nodup_cons.mpr ⟨fun h ↦ hn.notMem (List.mem_cons_of_mem _ h), hn.of_cons.of_cons⟩

/-- Expanding a neutral ear preserves the successor equation. The product on the right inserts
`y` in the old face immediately after `x`. -/
public theorem ear_successor (x z y : D) (l : List D) (hn : (x :: z :: y :: l).Nodup)
    (arcs : List (Band D)) (e : Band D) (he : e.1 = (z, y)) :
    pairing (e :: arcs) * (x :: z :: y :: l).formPerm =
      pairing arcs * (x :: l).formPerm * swap x y := by
  have hx := hn.notMem
  have hz := hn.of_cons.notMem
  simp only [List.mem_cons, not_or] at hx hz
  have pf (s : D) (h₁ : s ≠ x) (h₂ : s ∉ l) : (x :: l).formPerm s = s :=
    List.formPerm_apply_of_notMem (by simp [h₁, h₂])
  let p := (x :: l).formPerm
  have comm : p * swap z y = swap z y * p := by
    rw [mul_swap_eq_swap_mul, show p z = z from pf _ (Ne.symm hx.1) hz.2,
      show p y = y from pf _ (Ne.symm hx.2.1) hn.of_cons.of_cons.notMem]
  have tri : swap z y * swap x y * swap x z = swap x y := by
    rw [mul_assoc, mul_swap_eq_swap_mul (swap x y), swap_apply_left,
      swap_apply_of_ne_of_ne (Ne.symm hx.1) hz.1, ← mul_assoc, swap_comm z y,
      swap_mul_self, one_mul]
  rw [pairing_cons, he, grow_perimeter x z y l hn]
  change (pairing arcs * swap z y) * (p * swap x y * swap x z) = pairing arcs * p * swap x y
  calc _ = pairing arcs * (swap z y * p) * swap x y * swap x z := by simp [mul_assoc]
    _ = (pairing arcs * p) * (swap z y * swap x y * swap x z) := by rw [← comm]; simp [mul_assoc]
    _ = _ := by rw [tri]

omit [DecidableEq D] in
private theorem flat_rotate (lab : D → Syllable A) (u v : List D) (h : ColorFlat lab (u ++ v)) :
    ColorFlat lab (v ++ u) := by
  obtain ⟨hn, ⟨b, hc⟩, hp⟩ := h
  have hrot := List.perm_append_comm (l₁ := u) (l₂ := v)
  refine ⟨fun he ↦ hn (hrot.trans (he ▸ List.Perm.refl _) |>.eq_nil),
    ⟨b, fun d hd ↦ hc d (hrot.mem_iff.mpr hd)⟩, ?_⟩
  simp only [List.map_append, List.prod_append] at hp ⊢
  rw [eq_inv_of_mul_eq_one_right hp, inv_mul_cancel]

private theorem flat_unmodified (lab : D → Syllable A) (x : D) (t : Syllable A) (f : List D)
    (hx : x ∉ f) (hf : ColorFlat (Function.update lab x t) f) : ColorFlat lab f := by
  obtain ⟨hn, ⟨b, hc⟩, hval⟩ := hf
  have hnot (d : D) (hd : d ∈ f) : d ≠ x := fun e ↦ hx (e ▸ hd)
  refine ⟨hn, ⟨b, fun d hd ↦ by simpa [Function.update_of_ne (hnot d hd)] using hc d hd⟩, ?_⟩
  have eq := List.map_congr_left (l := f) (fun d hd ↦ congrArg Sigma.snd
    (Function.update_of_ne (hnot d hd) t lab))
  rwa [eq] at hval

private theorem flat_grow (lab : D → Syllable A) (x y : D) (pre : List D) (col : Bool) (a c : A)
    (hx : x ∉ pre) (ha : lab x = ⟨col, a⟩) (hc : lab y = ⟨col, c⟩)
    (hf : ColorFlat (Function.update lab x ⟨col, a * c⟩) (pre ++ [x])) :
    ColorFlat lab (pre ++ [x, y]) := by
  obtain ⟨_, ⟨b, hcol⟩, hprod⟩ := hf
  have hb : col = b := by simpa using hcol x (by simp)
  have hne (d : D) (hd : d ∈ pre) : d ≠ x := fun e ↦ hx (e ▸ hd)
  have he := List.map_congr_left (l := pre) (fun d hd ↦ congrArg Sigma.snd
    (Function.update_of_ne (hne d hd) (⟨col, a * c⟩ : Syllable A) lab))
  refine ⟨by simp, ⟨b, fun d hd ↦ ?_⟩, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | rfl | rfl
    · simpa only [Function.update_of_ne (hne d hd)] using hcol d (List.mem_append_left _ hd)
    · simpa [ha] using hb
    · simpa [hc] using hb
  · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Function.update_self, he] at hprod
    simpa [ha, hc] using hprod

private theorem grow_layout (lab : D → Syllable A) (x z y : D) (l : List D) (col : Bool) (a c : A)
    (hn : (x :: z :: y :: l).Nodup) (ha : lab x = ⟨col, a⟩) (hc : lab y = ⟨col, c⟩)
    (hz : lab z = ⟨!col, 1⟩) (arcs : List (Band D)) (fs : List (List D))
    (h : EarLayout (Function.update lab x ⟨col, a * c⟩) (x :: l) arcs fs) :
    ∃ es gs, EarLayout lab (x :: z :: y :: l) es gs := by
  have hzl := hn.of_cons.notMem
  have hxl := hn.notMem
  simp only [List.mem_cons, not_or] at hzl hxl
  have ho := List.nodup_cons.mpr (And.intro hxl.2.2 hn.of_cons.of_cons.of_cons)
  obtain ⟨f, hf, hxf⟩ := List.mem_flatten.mp (h.partition.mem_iff.mpr List.mem_cons_self)
  let r := fs.erase f
  have ps : fs.Perm (r ++ [f]) := (List.perm_cons_erase hf).trans
    (List.perm_append_comm (l₁ := [f]) (l₂ := r))
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hxf
  let pre := v ++ u
  have rot := rotate_before u v x
  have fp := (List.nodup_flatten.mp (h.partition.symm.nodup ho)).1 _ hf
  have frotate := List.formPerm_eq_of_isRotated fp rot
  have pp : (r.flatten ++ (pre ++ [x])).Perm (x :: l) := by
    apply (rot.perm.symm.append_left r.flatten).trans
    simpa using ps.flatten.symm.trans h.partition
  have nod : ((r.flatten ++ pre) ++ [x]).Nodup := by
    simpa [List.append_assoc] using pp.symm.nodup ho
  have fresh : x ∉ r.flatten ++ pre := fun e ↦ (List.nodup_append.mp nod).2.2 x e x (by simp) rfl
  let edge : Band D := ⟨(z, y), hzl.1⟩
  let grown := pre ++ [x, y]
  let faces := r ++ [grown, [z]]
  refine ⟨edge :: arcs, faces, ?_⟩
  constructor
  · change ([z, y] ++ arcs.flatMap ends).Perm _
    exact (h.cover.append_left [z, y]).trans (List.perm_middle (l₁ := [z, y]) (l₂ := l) (a := x))
  · apply List.perm_iff_count.mpr
    intro d
    have eq := pp.count_eq d
    simp [faces, grown, List.count_append, List.count_cons] at eq ⊢
    omega
  · intro f hmem
    simp only [faces, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | rfl | rfl
    · have hf' := ps.mem_iff.mpr (List.mem_append_left _ hm)
      exact flat_unmodified _ _ _ _ (fun hh ↦ fresh (List.mem_append_left _
        (List.mem_flatten.mpr ⟨f, hm, hh⟩))) (h.flat f hf')
    · apply flat_grow lab x y pre col a c (fun e ↦ fresh (List.mem_append_right _ e)) ha hc
      simpa [pre, List.append_assoc] using flat_rotate (Function.update lab x ⟨col, a * c⟩)
        (u ++ [x]) v (by simpa [List.append_assoc] using h.flat _ hf)
    · exact ⟨by simp, ⟨!col, by simp [hz]⟩, by simp [hz]⟩
  · intro e hem
    rcases List.mem_cons.mp hem with rfl | hem
    · change (lab z).1 ≠ (lab y).1
      simp [hz, hc]
    · have same (d : D) : (Function.update lab x (⟨col, a * c⟩ : Syllable A) d).1 = (lab d).1 := by
        by_cases eq : d = x <;> simp [eq, ha, Function.update_of_ne]
      simpa only [same] using h.opposite e hem
  · have eqold : facePerm fs = facePerm r * (pre ++ [x]).formPerm := by
      rw [facePerm_perm (h.partition.symm.nodup ho) ps]
      simp [facePerm, frotate, pre]
    have eqnew : facePerm faces = facePerm fs * swap x y := by
      rw [eqold]
      simp [faces, facePerm, grown, List.formPerm_append_pair, mul_assoc]
    rw [eqnew, h.successor, ear_successor x z y l hn arcs edge rfl]
  · change (r ++ [grown, [z]]).length = _
    have hl := ps.length_eq
    have count := h.count
    simp at hl ⊢
    omega

private theorem base_layout (lab : D → Syllable A) (x y : D) (hxy : x ≠ y) (b : Bool)
    (hx : lab x = ⟨b, 1⟩) (hy : lab y = ⟨!b, 1⟩) :
    ∃ es fs, EarLayout lab [x, y] es fs := by
  let e : Band D := ⟨(x, y), hxy⟩
  refine ⟨[e], [[x], [y]], ⟨List.Perm.refl _, List.Perm.refl _, ?_, ?_, ?_, rfl⟩⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨by simp, ⟨b, by simp [hx]⟩, by simp [hx]⟩
    · exact ⟨by simp, ⟨!b, by simp [hy]⟩, by simp [hy]⟩
  · intro a ha
    obtain rfl : a = e := List.mem_singleton.mp ha
    simp [e, hx, hy]
  · simp [pairing, facePerm, e]

/-- A neutral-ear certificate gives an actual dart matching and flat faces on the specified
original occurrences. In particular the successor equation and the disk Euler count hold for the
same pairing, not just for some two decompositions of the same boundary word. -/
public theorem layout_of_ears {w : List (Syllable A)} (h : EarDisk w) :
    ∀ (lab : D → Syllable A) (l : List D), l.Nodup → l.map lab = w →
      ∃ es fs, EarLayout lab l es fs := by
  induction h with
  | pair b =>
    intro lab l hn he
    obtain ⟨x, t, rfl, hx, ht⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨y, r, rfl, hy, hr⟩ := List.map_eq_cons_iff.mp ht
    obtain rfl : r = [] := List.map_eq_nil_iff.mp hr
    exact base_layout lab x y (fun e ↦ hn.notMem (by simp [e])) b hx hy
  | @ear b a c w h ih =>
    intro lab l hn he
    obtain ⟨x, t, rfl, hx, ht⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨z, s, rfl, hz, hs⟩ := List.map_eq_cons_iff.mp ht
    obtain ⟨y, r, rfl, hy, hres⟩ := List.map_eq_cons_iff.mp hs
    let old := Function.update lab x (⟨b, a * c⟩ : Syllable A)
    have fresh : x ∉ r := fun h ↦ hn.notMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have oldmap : r.map old = r.map lab := List.map_congr_left fun d hd ↦
      Function.update_of_ne (show d ≠ x from fun e ↦ fresh (e ▸ hd)) _ _
    obtain ⟨es, fs, h₀⟩ := ih old (x :: r) (List.nodup_cons.mpr ⟨fresh, hn.of_cons.of_cons.of_cons⟩)
      (by rw [List.map_cons, oldmap, hres]; simp [old])
    exact grow_layout lab x z y r b a c hn hx hy hz es fs h₀
  | @rotate a b rot _ ih =>
    intro lab l hn he
    obtain ⟨k, hk⟩ := rot.symm
    have hl : (l.rotate k).map lab = a := by rw [List.map_rotate, he, hk]
    obtain ⟨es, fs, h₀⟩ := ih lab (l.rotate k) (List.nodup_rotate.mpr hn) hl
    refine ⟨es, fs, h₀.cover.trans (l.rotate_perm k), h₀.partition.trans (l.rotate_perm k),
      h₀.flat, h₀.opposite, ?_, h₀.count⟩
    simpa only [List.formPerm_rotate _ hn] using h₀.successor

/-- Inside a layout the face successor preserves the color of each syllable. -/
public theorem EarLayout.next_color {lab : D → Syllable A} {l : List D} {arcs : List (Band D)}
    {faces : List (List D)} (h : EarLayout lab l arcs faces) (hn : l.Nodup) {d : D} (hd : d ∈ l) :
    (lab (pairing arcs (l.formPerm d))).1 = (lab d).1 := by
  obtain ⟨f, hf, hm⟩ := List.mem_flatten.mp (h.partition.mem_iff.mpr hd)
  let r := faces.erase f
  have ps : faces.Perm (r ++ [f]) := (List.perm_cons_erase hf).trans
    (List.perm_append_comm (l₁ := [f]) (l₂ := r))
  have n₀ := h.partition.symm.nodup hn
  have fresh : ∀ x ∈ f, x ∉ r.flatten := by
    have hnd : (r.flatten ++ f).Nodup := by simpa using ps.flatten.nodup n₀
    exact fun x hx hx' ↦ (List.nodup_append.mp hnd).2.2 _ hx' _ hx rfl
  have pout (g : List (List D)) (x : D) (hx : x ∉ g.flatten) : facePerm g x = x := by
    induction g with
    | nil => rfl
    | cons t g ih =>
      simp only [List.flatten_cons, List.mem_append, not_or] at hx
      change t.formPerm (facePerm g x) = x
      rw [ih hx.2, List.formPerm_apply_of_notMem hx.1]
  have eq : facePerm faces = facePerm r * f.formPerm := by
    rw [facePerm_perm n₀ ps]; simp [facePerm]
  have mem := List.formPerm_apply_mem_of_mem hm
  have val : pairing arcs (l.formPerm d) = f.formPerm d := by
    change (pairing arcs * l.formPerm) d = _
    rw [← h.successor, eq, Perm.mul_apply, pout _ _ (fresh _ mem)]
  obtain ⟨b, hb⟩ := (h.flat f hf).2.1
  rw [val, hb _ hm, hb _ mem]

/-- No two chords of a layout share an endpoint. -/
public theorem EarLayout.separate {lab : D → Syllable A} {l : List D} {arcs : List (Band D)}
    {faces : List (List D)} (h : EarLayout lab l arcs faces) (hn : l.Nodup) : Separate arcs := by
  have hh : (arcs.map ends).flatten.Nodup := h.cover.symm.nodup hn
  exact List.pairwise_map.mp (List.nodup_flatten.mp hh).2

/-- Each original polygon can be distinguished by an index constant on its face circuit. -/
public theorem EarLayout.face_identifiers {lab : D → Syllable A} {l : List D} {arcs : List (Band D)}
    {fs : List (List D)} (layout : EarLayout lab l arcs fs) (hn : l.Nodup) (hfull : ∀ d, d ∈ l) :
    ∃ f : D → Fin fs.length, Function.Surjective f ∧
      ∀ d, f (pairing arcs (l.formPerm d)) = f d := by
  have fl : FaceList fs := ⟨layout.partition.symm.nodup hn,
    fun d ↦ layout.partition.mem_iff.mpr (hfull d), fun g hg ↦ (layout.flat g hg).1⟩
  simpa only [layout.successor, Equiv.Perm.mul_apply] using fl.identifiers

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
