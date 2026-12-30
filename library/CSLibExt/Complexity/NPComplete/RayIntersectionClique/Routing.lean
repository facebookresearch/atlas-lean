/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Grid
public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Book
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Subperm

/-!
# Recovering the logical tile from a page layout

Vertex labels below 311 are the original tap and clause vertices. The other 158 vertices are
paired by upper chords. At each such pair the two lower attachments replace one logical edge
by a path with two private interior vertices. Only the attachments depend on the literal mask.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

open Grid

/-- Map a potential edge label to the code prescribing when its attachments are present.
The two unused alternatives to the border pins are omitted by `lower`. -/
def tag (i : ℕ) : ℕ :=
  match i with
  | 357 | 363 => 1
  | 358 | 362 => 2
  | 381 => 3
  | 382 => 4
  | 384 => 5
  | 385 => 6
  | _ => 0

/-- The lower page with the two permanently inactive pin alternatives omitted. -/
def lower (o : Bool) := (localPage o false).filter fun e => e.2.2 != 380 && e.2.2 != 383

/-- Active chords on the page, still in local spine order. The edge label remains attached. -/
def active (o high : Bool) (m : Mode) : List Chord :=
  if high then localPage o true else (lower o).filter fun e => on m (tag e.2.2)

/-- Lookup of the logical vertex at a local spine position, with zero outside the table. -/
def vertex (o : Bool) (i : ℕ) := (order o).getD i 0

private def canon (e : Chord) : Chord := (min e.1 e.2.1, max e.1 e.2.1, e.2.2)

private def routed (o : Bool) : List Chord :=
  ((lower o).map fun e => canon (vertex o e.1, vertex o e.2.1, tag e.2.2)) ++
  ((localPage o true).map fun e => canon (vertex o e.1, vertex o e.2.1, 0))

private def direct (o : Bool) := (routed o).filter fun e => e.2.1 < 311

private abbrev Path := Chord × ℕ × ℕ

private def replace (p : Path) : List Chord :=
  [canon (p.1.1, p.2.1, p.1.2.2), canon (p.2.1, p.2.2, 0), canon (p.2.2, p.1.2.1, p.1.2.2)]

private def inside (ps : List Path) := ps.flatMap fun p => [p.2.1, p.2.2]

private def paths (o : Bool) : List Path :=
  if o then [
    ((17, 18, 0), 317, 464), ((19, 0, 0), 463, 318), ((39, 40, 0), 315, 466),
    ((41, 20, 0), 465, 316), ((45, 46, 0), 390, 381), ((50, 51, 0), 380, 391),
    ((61, 62, 0), 386, 383), ((64, 65, 0), 382, 387), ((69, 70, 0), 378, 395),
    ((75, 66, 0), 394, 379), ((81, 82, 0), 325, 458), ((84, 85, 0), 457, 326),
    ((106, 107, 0), 355, 356), ((115, 116, 0), 353, 360), ((121, 112, 0), 359, 354),
    ((124, 125, 0), 455, 328), ((131, 122, 0), 327, 456), ((133, 134, 0), 453, 330),
    ((139, 140, 0), 329, 454), ((150, 151, 0), 409, 414), ((155, 142, 0), 413, 410),
    ((156, 157, 0), 423, 402), ((163, 164, 0), 401, 424), ((167, 168, 0), 323, 460),
    ((170, 171, 0), 459, 324), ((178, 179, 0), 461, 322), ((183, 176, 0), 321, 462),
    ((186, 187, 0), 448, 447), ((189, 184, 0), 446, 449), ((191, 192, 0), 332, 451),
    ((194, 195, 0), 450, 333), ((200, 201, 0), 313, 312), ((201, 202, 0), 311, 468),
    ((203, 204, 0), 467, 314), ((210, 212, 0), 431, 372), ((211, 212, 0), 432, 371),
    ((213, 14, 0), 373, 430), ((215, 22, 0), 370, 433), ((218, 219, 0), 389, 388),
    ((217, 13, 0), 374, 429), ((220, 10, 0), 375, 428), ((225, 226, 0), 392, 393),
    ((224, 25, 0), 369, 434), ((227, 26, 0), 368, 435), ((231, 232, 0), 385, 384),
    ((233, 95, 0), 377, 396), ((235, 96, 0), 376, 397), ((239, 240, 0), 345, 346),
    ((238, 29, 0), 343, 436), ((239, 91, 0), 344, 367), ((241, 30, 0), 342, 437),
    ((243, 88, 0), 347, 366), ((246, 247, 0), 357, 358), ((245, 33, 0), 341, 438),
    ((248, 34, 0), 340, 439), ((252, 253, 0), 365, 348), ((253, 254, 0), 349, 364),
    ((258, 128, 0), 350, 363), ((259, 260, 0), 351, 362), ((259, 261, 0), 352, 361),
    ((267, 268, 0), 416, 415), ((266, 9, 0), 398, 427), ((269, 6, 0), 399, 426),
    ((271, 78, 0), 408, 417), ((274, 275, 0), 412, 411), ((273, 5, 0), 400, 425),
    ((280, 281, 0), 418, 407), ((281, 282, 0), 406, 419), ((286, 174, 0), 405, 420),
    ((287, 288, 0), 404, 421), ((287, 289, 0), 403, 422), ((294, 296, 0), 444, 335),
    ((295, 296, 0), 445, 334), ((294, 38, 1), 443, 442), ((297, 36, 2), 337, 440),
    ((297, 37, 1), 336, 441), ((301, 302, 0), 339, 338), ((303, 207, 0), 331, 452),
    ((308, 1, 3), 319, 320)]
  else [
    ((17, 18, 0), 311, 468), ((19, 0, 0), 467, 312), ((21, 22, 0), 461, 322),
    ((39, 40, 0), 321, 462), ((45, 46, 0), 421, 402), ((51, 52, 0), 401, 422),
    ((58, 59, 0), 417, 404), ((64, 65, 0), 403, 418), ((69, 70, 0), 406, 415),
    ((75, 66, 0), 414, 407), ((77, 78, 0), 356, 337), ((81, 82, 0), 336, 447),
    ((84, 85, 0), 446, 357), ((106, 107, 0), 386, 387), ((115, 116, 0), 384, 391),
    ((121, 112, 0), 390, 385), ((124, 125, 0), 444, 359), ((131, 122, 0), 358, 445),
    ((133, 134, 0), 442, 361), ((139, 140, 0), 360, 443), ((150, 151, 0), 338, 353),
    ((155, 142, 0), 352, 339), ((156, 157, 0), 451, 332), ((163, 164, 0), 331, 452),
    ((167, 168, 0), 334, 449), ((170, 171, 0), 448, 335), ((177, 178, 0), 465, 316),
    ((183, 176, 0), 315, 466), ((186, 187, 0), 437, 436), ((189, 184, 0), 435, 438),
    ((191, 192, 0), 363, 440), ((194, 195, 0), 439, 364), ((200, 201, 0), 319, 318),
    ((201, 202, 0), 317, 464), ((203, 204, 0), 463, 320), ((210, 212, 0), 459, 324),
    ((211, 212, 0), 460, 323), ((213, 14, 0), 325, 458), ((218, 219, 0), 420, 419),
    ((217, 13, 0), 326, 457), ((220, 10, 0), 327, 456), ((225, 226, 0), 412, 413),
    ((224, 25, 0), 400, 423), ((227, 26, 0), 399, 424), ((229, 48, 0), 408, 411),
    ((231, 232, 0), 410, 409), ((233, 95, 0), 405, 416), ((239, 240, 0), 376, 377),
    ((238, 29, 0), 374, 425), ((239, 91, 0), 375, 398), ((241, 30, 0), 373, 426),
    ((243, 88, 0), 378, 397), ((246, 247, 0), 388, 389), ((245, 33, 0), 372, 427),
    ((248, 34, 0), 371, 428), ((252, 253, 0), 396, 379), ((253, 254, 0), 380, 395),
    ((258, 128, 0), 381, 394), ((259, 260, 0), 382, 393), ((259, 261, 0), 383, 392),
    ((267, 268, 0), 355, 354), ((266, 9, 0), 328, 455), ((269, 6, 0), 329, 454),
    ((274, 275, 0), 351, 350), ((273, 5, 0), 330, 453), ((279, 160, 0), 340, 349),
    ((280, 281, 0), 344, 343), ((281, 282, 0), 342, 345), ((286, 174, 0), 341, 346),
    ((287, 288, 0), 348, 347), ((289, 181, 0), 333, 450), ((294, 296, 0), 433, 366),
    ((295, 296, 0), 434, 365), ((294, 38, 1), 432, 431), ((297, 36, 2), 368, 429),
    ((297, 37, 1), 367, 430), ((301, 302, 0), 370, 369), ((303, 207, 0), 362, 441),
    ((308, 1, 3), 313, 314)]

-- The two permutations below compare endpoint pairs and activation conditions, not just counts.
private theorem source_layout (o : Bool) :
    (logical.map canon).Perm (direct o ++ (paths o).map fun p => canon p.1) := by
  cases o <;> decide +kernel

private theorem dest_layout (o : Bool) :
    (routed o).Perm (direct o ++ (paths o).flatMap replace) := by
  cases o <;> decide +kernel

private theorem fresh_layout (o : Bool) :
    ((List.range 311) ++ inside (paths o)).Perm (List.range 469) ∧
      (paths o).length = 79 ∧
      (∀ p ∈ paths o, p.1.1 < 311 ∧ p.1.2.1 < 311) := by
  cases o <;> decide +kernel

private def Permit (m : Mode) (f : ℕ → Bool) (e : Chord) : Prop :=
  on m e.2.2 = true → f e.1 = true → f e.2.1 = false

private theorem permit_canon {m : Mode} {f : ℕ → Bool} {e : Chord} :
    Permit m f (canon e) ↔ Permit m f e := by
  rcases le_total e.1 e.2.1 with h | h
  · simp only [Permit, canon, min_eq_left h, max_eq_right h]
  · simp only [Permit, canon, min_eq_right h, max_eq_left h]
    grind

private theorem source_iff {m : Mode} {f : ℕ → Bool} (o : Bool) :
    Safe (edges m) f ↔ (∀ e ∈ direct o, Permit m f e) ∧ (∀ p ∈ paths o, Permit m f p.1) := by
  have h : Safe (edges m) f ↔ ∀ e ∈ logical.map canon, Permit m f e := by
    rw [List.forall_mem_map]
    simp only [permit_canon]
    simp only [Safe, edges, List.forall_mem_map, List.mem_filter, Permit, and_imp]
  rw [h, show (∀ e ∈ logical.map canon, Permit m f e) ↔
      (∀ e ∈ direct o ++ (paths o).map (fun p => canon p.1), Permit m f e) from
        forall_congr' fun _ => imp_congr_left (source_layout o).mem_iff,
    List.forall_mem_append, List.forall_mem_map]
  simp only [permit_canon]

/-- No local edge, including every permanent upper chord, has both ends selected. -/
def Free (o : Bool) (m : Mode) (f : ℕ → Bool) : Prop :=
  ∀ high, ∀ e ∈ active o high m, f e.1 = true → f e.2.1 = false

private theorem dest_iff {m : Mode} {f : ℕ → Bool} (o : Bool) :
    Free o m (f ∘ vertex o) ↔ (∀ e ∈ direct o, Permit m f e) ∧
      ∀ p ∈ paths o, ∀ e ∈ replace p, Permit m f e := by
  have h : Free o m (f ∘ vertex o) ↔ ∀ e ∈ routed o, Permit m f e := by
    rw [routed, List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
    simp only [permit_canon]
    simp only [Free, Bool.forall_bool, active, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      Function.comp_apply, and_imp, Permit, show on m 0 = true from rfl, true_implies]
  rw [h, show (∀ e ∈ routed o, Permit m f e) ↔
      (∀ e ∈ direct o ++ (paths o).flatMap replace, Permit m f e) from
        forall_congr' fun _ => imp_congr_left (dest_layout o).mem_iff,
    List.forall_mem_append, List.forall_mem_flatMap]

private theorem permit_mono {m : Mode} {f g : ℕ → Bool} {e : Chord}
    (h : ∀ i, g i = true → f i = true) (he : Permit m f e) : Permit m g e := by
  intro h₁ h₂
  exact Bool.eq_false_iff.mpr fun h₃ => Bool.eq_false_iff.mp (he h₁ (h _ h₂)) (h _ h₃)

/-- By `List.countP_erase`, deleting one label loses at most one selection in a list
without repetition. -/
theorem drop_le (f : ℕ → Bool) (v : ℕ) {vs : List ℕ} (h : vs.Nodup) :
    vs.countP f ≤ vs.countP (fun i => if i = v then false else f i) + 1 := by
  have he := List.countP_erase f vs v
  rw [h.erase_eq_filter, List.countP_filter] at he
  have eq : (fun i => if i = v then false else f i) = (fun i => f i && (i != v)) := by
    funext i
    by_cases hi : i = v <;> simp [hi]
  rw [eq, he]
  split <;> omega

private theorem contract {m : Mode} {f : ℕ → Bool} {ps : List Path}
    (h : ∀ p ∈ ps, ∀ e ∈ replace p, Permit m f e) :
    ∃ g : ℕ → Bool, (∀ i, g i = true → f i = true) ∧ (∀ p ∈ ps, Permit m g p.1) ∧
      (List.range 311).countP f + (inside ps).countP f ≤ (List.range 311).countP g + ps.length := by
  induction ps with
  | nil => exact ⟨f, fun _ => id, by simp, by simp [inside]⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨g, hgf, hp, hg⟩ := ih h.2
    have h₁ := h.1
    simp only [replace, List.forall_mem_cons, permit_canon, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at h₁
    rw [show inside (p :: ps) = p.2.1 :: p.2.2 :: inside ps from rfl,
      List.countP_cons, List.countP_cons, List.length_cons]
    simp only [List.forall_mem_cons]
    by_cases he : Permit m g p.1
    · refine ⟨g, hgf, ⟨he, hp⟩, ?_⟩
      have hmid := h₁.2.1 rfl
      change f p.2.1 = true → f p.2.2 = false at hmid
      split_ifs <;> first | omega | grind
    · unfold Permit at he
      push Not at he
      obtain ⟨ha, hb, hc⟩ := he
      let g' := fun i => if i = p.1.1 then false else g i
      have hd (i : ℕ) : g' i = true → g i = true := by simp [g']
      have hx : f p.2.1 = false := h₁.1 ha (hgf _ hb)
      have hy : f p.2.2 = false := Bool.eq_false_iff.mpr fun hy =>
        Bool.eq_false_iff.mp (h₁.2.2 ha hy) (hgf _ (by simpa using hc))
      refine ⟨g', fun i hi => hgf _ (hd i hi), ⟨by simp [Permit, g'],
        fun q hq => permit_mono hd (hp q hq)⟩, ?_⟩
      have ht := drop_le g p.1.1 (List.nodup_range (n := 311))
      simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, add_zero]
      unfold g'
      omega

private theorem expand {m : Mode} {f : ℕ → Bool} {ps : List Path}
    (h : ∀ p ∈ ps, Permit m f p.1) (hb : ∀ p ∈ ps, p.1.1 < 311 ∧ p.1.2.1 < 311)
    (hn : ((List.range 311) ++ inside ps).Nodup) :
    ∃ g : ℕ → Bool, (∀ i < 311, g i = f i) ∧ (∀ p ∈ ps, ∀ e ∈ replace p, Permit m g e) ∧
      (inside ps).countP g = ps.length := by
  induction ps with
  | nil => exact ⟨f, fun _ _ => rfl, by simp, by simp [inside]⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h hb
    rw [show inside (p :: ps) = p.2.1 :: p.2.2 :: inside ps from rfl, List.nodup_append,
      List.nodup_cons, List.nodup_cons] at hn
    have ha : 311 ≤ p.2.1 := by
      by_contra! hh
      exact hn.2.2 _ (List.mem_range.mpr hh) p.2.1 (by simp) rfl
    have hb' : 311 ≤ p.2.2 := by
      by_contra! hh
      exact hn.2.2 _ (List.mem_range.mpr hh) p.2.2 (by simp) rfl
    have hab : p.2.1 ≠ p.2.2 := fun h => hn.2.1.1 (List.mem_cons.mpr (Or.inl h))
    obtain ⟨g, hg, hsafe, hc⟩ := ih h.2 hb.2 (List.nodup_append.mpr
      ⟨hn.1, hn.2.1.2.2, fun i hi j hj => hn.2.2 i hi j (by simp [hj])⟩)
    let g' := fun i => if i = p.2.1 then !(f p.1.1) else if i = p.2.2 then f p.1.1 else g i
    have hx (i : ℕ) (hi : i < 311) : g' i = f i := by
      simp [g', show i ≠ p.2.1 by omega, show i ≠ p.2.2 by omega, hg i hi]
    have hy (i : ℕ) (hi : i ∈ inside ps) : g' i = g i := by
      have h₁ : i ≠ p.2.1 := by rintro rfl; exact hn.2.1.1 (by simp [hi])
      have h₂ : i ≠ p.2.2 := by rintro rfl; exact hn.2.1.2.1 hi
      simp [g', h₁, h₂]
    have h₁ : g' p.2.1 = !(f p.1.1) := by simp [g']
    have h₂ : g' p.2.2 = f p.1.1 := by simp [g', Ne.symm hab]
    refine ⟨g', hx, List.forall_mem_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [replace, List.forall_mem_cons, permit_canon, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      simp only [Permit, h₁, h₂, hx _ hb.1.1, hx _ hb.1.2]
      have := h.1
      unfold Permit at this
      grind
    · intro q hq
      have hs := hsafe q hq
      have hr : q.2.1 ∈ inside ps := List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      have ht : q.2.2 ∈ inside ps := List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      simp only [replace, List.forall_mem_cons, permit_canon, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hs ⊢
      simpa only [Permit, hy _ hr, hy _ ht,
        hx _ (hb.2 q hq).1, hx _ (hb.2 q hq).2, hg _ (hb.2 q hq).1, hg _ (hb.2 q hq).2] using hs
    · have eq : (inside ps).countP g' = (inside ps).countP g :=
        List.countP_congr fun i hi => by rw [hy i hi]
      rw [show inside (p :: ps) = p.2.1 :: p.2.2 :: inside ps from rfl,
        List.countP_cons, List.countP_cons, eq, hc, h₁, h₂]
      cases f p.1.1 <;> simp


private theorem order_length (o : Bool) : (order o).length = 469 :=
  (order_perm o).length_eq.trans List.length_range

private theorem count_vertex (o : Bool) (f : ℕ → Bool) :
    (List.range 469).countP (f ∘ vertex o) =
      (List.range 311).countP f + (inside (paths o)).countP f := by
  have h : (List.range 469).map (vertex o) = order o := by
    apply List.ext_getElem (by simp [order_length])
    intro i h₁ h₂
    rw [List.getElem_map, List.getElem_range, vertex, List.getD_eq_getElem _ _ h₂]
  rw [← List.countP_map, h, (order_perm o).countP_eq,
    ← (fresh_layout o).1.countP_eq, List.countP_append]

private theorem recover {o : Bool} {m : Mode} {f : ℕ → Bool} (h : Free o m f) :
    ∃ g, Safe (edges m) g ∧ (∀ i < 469, g (vertex o i) = true → f i = true) ∧
      (List.range 469).countP f ≤ (List.range 311).countP g + 79 := by
  let t := fun i => f ((order o).idxOf i)
  have ht (i : ℕ) (hi : i < 469) : t (vertex o i) = f i := by
    have hi' : i < (order o).length := (order_length o).symm ▸ hi
    have hn := (order_perm o).nodup_iff.mpr List.nodup_range
    unfold t vertex
    rw [List.getD_eq_getElem _ _ hi', hn.idxOf_getElem]
  have h' : Free o m (t ∘ vertex o) := by
    intro high e he
    have he' : e ∈ localPage o high := by
      cases high
      · exact (List.mem_filter.mp (List.mem_filter.mp he).1).1
      · exact he
    have hb := (valid_localPage o high).1 e he'
    simpa only [Function.comp_apply, ht e.1 (by omega), ht e.2.1 hb.2.2.1] using h high e he
  obtain ⟨hd, hp⟩ := (dest_iff o).mp h'
  obtain ⟨g, hg, he, hle⟩ := contract hp
  refine ⟨g, (source_iff o).mpr ⟨fun e he => permit_mono hg (hd e he), he⟩,
    fun i hi hx => (ht i hi) ▸ hg _ hx, ?_⟩
  have e : (List.range 469).countP f = (List.range 469).countP (t ∘ vertex o) := by
    apply List.countP_congr
    intro i hi
    rw [Function.comp_apply, ht i (List.mem_range.mp hi)]
  rw [e, count_vertex, ← (fresh_layout o).2.1]
  exact hle

private theorem complete {m : Mode} {f : ℕ → Bool} (o : Bool) (h : Safe (edges m) f) :
    ∃ g, Free o m g ∧ (∀ i < 469, vertex o i < 311 → g i = f (vertex o i)) ∧
      (List.range 469).countP g = (List.range 311).countP f + 79 := by
  obtain ⟨hd, hp⟩ := (source_iff o).mp h
  obtain ⟨hperm, hlen, hb⟩ := fresh_layout o
  obtain ⟨t, ht, hs, hc⟩ := expand hp hb (hperm.nodup_iff.mpr List.nodup_range)
  refine ⟨t ∘ vertex o, (dest_iff o).mpr ⟨?_, hs⟩, fun i _ hi => ht _ hi, ?_⟩
  · intro e he
    have he' := List.mem_filter.mp he
    have h₁ : e.1 ≤ e.2.1 := by
      rcases List.mem_append.mp he'.1 with h | h <;>
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp h <;>
          exact le_trans (min_le_left _ _) (le_max_left _ _)
    have h₂ := of_decide_eq_true he'.2
    unfold Permit
    rw [ht _ (h₁.trans_lt h₂), ht _ h₂]
    exact hd e he
  · rw [count_vertex, hc, hlen]
    congr 1
    exact List.countP_congr fun i hi => by rw [ht _ (List.mem_range.mp hi)]

/-- At the eight terminals, west and east exchange roles between rows of opposite parity.
The north and south pairs have the same phase. -/
def Ports (o : Bool) (f : ℕ → Bool) (w n e : Bool) : Prop :=
  Tap f 0 (if o then e else w) ∧ Tap f 2 n ∧ Tap f 4 (if o then w else e) ∧ Tap f 6 n

private theorem port_values (o : Bool) {f : ℕ → Bool} {w n e : Bool}
    (h₁ : Tap f 18 w) (h₂ : Tap f 40 n) (h₃ : Tap f 176 n) (h₄ : Tap f 202 e) :
    Ports o (f ∘ vertex o) w n e := by
  cases o
  · exact ⟨h₁, h₃, h₄, h₂⟩
  · exact ⟨h₄, h₂, h₁, h₃⟩

/-- Before the seam pair is added a free tile has score at most 229. At equality it contains
all terminal choices for a consistent gate state, including the active boundary constraints. -/
theorem free_bound {o : Bool} {m : Mode} {f : ℕ → Bool} (h : Free o m f) :
    (List.range 469).countP f ≤ 229 ∧ (229 ≤ (List.range 469).countP f →
      ∃ w n g, Ports o g w n (east m w n) ∧ (∀ i < 8, g i = true → f i = true) ∧
        (m.left → w = false) ∧ (m.right → east m w n = true)) := by
  obtain ⟨t, ht, hs, hc⟩ := recover h
  have h₀ := score_le ht
  refine ⟨by omega, fun hle => ?_⟩
  obtain ⟨w, n, h₁, h₂, h₃, h₄, hw, he⟩ := (tile m).1 t ht (by omega)
  exact ⟨w, n, _, port_values o h₁ h₂ h₃ h₄, fun i hi => hs i (by omega), hw, he⟩

/-- Any consistent setting of the west and north inputs of a tile in either order gives
229 independent internal positions with exactly the prescribed terminal phases. -/
theorem free_exists (o : Bool) (m : Mode) (w n : Bool) (hw : m.left → w = false)
    (he : m.right → east m w n = true) :
    ∃ g, Free o m g ∧ (List.range 469).countP g = 229 ∧ Ports o g w n (east m w n) := by
  obtain ⟨f, hf, hs, h₁, h₂, h₃, h₄⟩ := (tile m).2 w n hw he
  obtain ⟨g, hg, ht, hc⟩ := complete o hf
  have hp := port_values o h₁ h₂ h₃ h₄
  have eq (i : ℕ) (hi : i < 8) : g i = (f ∘ vertex o) i := by
    apply ht i (by omega)
    have h : (List.range 8).all (fun i => vertex o i < 311) = true := by cases o <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
  refine ⟨g, hg, by omega, ?_⟩
  simp only [Ports, Tap] at hp ⊢
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]
  exact hp

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book
