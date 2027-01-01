/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.SewnEuler
public import MathlibExt.GroupTheory.WiegoldNormalRank.SmoothTurns
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Smoothing cut junctures at the ends of sewn segments

In each section there are two cut occurrences for each of the `s + 1` stem vertices, including
its base and tip. All other occurrences are the `r - 1` true relator junctures. In particular an
outer gap does not introduce a turn endpoint and the rim padding does not introduce one either.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon

variable {n : ℕ} {s r : Fin n → ℕ}

/-- The junctures between consecutive letters of a padded rim, excluding the repeated left
color at its wrap. These are in bijection with the letters of the original powered relator. -/
public abbrev RimJunctures {n : ℕ} (r : Fin n → ℕ) := Σ i, {j : Fin (r i) // 0 < j.val}

private abbrev Slots (s r : Fin n → ℕ) := RimJunctures r ⊕ (Bool × (Σ i, Fin (s i + 1)))

private def fromSlot (hr : ∀ i, 0 < r i) : Slots s r → CutDart s r
  | .inl ⟨i, ⟨j, _⟩⟩ => ⟨i, .inr (.inr j)⟩
  | .inr (false, ⟨i, j⟩) => Fin.lastCases (⟨i, .inr (.inr ⟨0, hr i⟩)⟩ : CutDart s r)
      (fun k ↦ ⟨i, .inr (.inl (false, k))⟩) j
  | .inr (true, ⟨i, j⟩) => Fin.cases (⟨finRotate n i, .inl ()⟩ : CutDart s r)
      (fun k ↦ ⟨i, .inr (.inl (true, k))⟩) j

private theorem fromSlot_last (hr : ∀ i, 0 < r i) (i : Fin n) :
    fromSlot (s := s) hr (.inr (false, ⟨i, Fin.last (s i)⟩)) = ⟨i, .inr (.inr ⟨0, hr i⟩)⟩ := by
  simp [fromSlot]

private def toSlot : CutDart s r → Slots s r
  | ⟨i, .inl _⟩ => .inr (true, ⟨(finRotate n).symm i, 0⟩)
  | ⟨i, .inr (.inl (false, j))⟩ => .inr (false, ⟨i, j.castSucc⟩)
  | ⟨i, .inr (.inl (true, j))⟩ => .inr (true, ⟨i, j.succ⟩)
  | ⟨i, .inr (.inr j)⟩ => if h : 0 < j.val then .inl ⟨i, ⟨j, h⟩⟩
      else .inr (false, ⟨i, Fin.last (s i)⟩)

private def slotEquiv (hr : ∀ i, 0 < r i) : Slots s r ≃ CutDart s r where
  toFun := fromSlot hr
  invFun := toSlot
  left_inv := by
    rintro (⟨i, ⟨j, h⟩⟩ | ⟨b, ⟨i, j⟩⟩)
    · simp [fromSlot, toSlot, h]
    · cases b with
      | false => induction j using Fin.lastCases <;> simp [fromSlot, toSlot]
      | true =>
        induction j using Fin.cases with
        | zero =>
          exact congrArg (fun k ↦ (Sum.inr (true, ⟨k, 0⟩) : Slots s r))
            ((finRotate n).symm_apply_apply i)
        | succ k => rfl
  right_inv := by
    rintro ⟨i, u | (⟨b, j⟩ | j)⟩
    · cases u
      exact congrArg (fun k ↦ (⟨k, .inl ()⟩ : CutDart s r)) ((finRotate n).apply_symm_apply i)
    · cases b <;> simp [toSlot, fromSlot]
    · by_cases h : 0 < j.val
      · simp [toSlot, fromSlot, h]
      · obtain rfl : j = ⟨0, hr i⟩ := Fin.ext (by dsimp; omega)
        simp [toSlot, fromSlot]

private def toggle : Slots s r → Slots s r
  | .inl t => .inl t
  | .inr (b, t) => .inr (!b, t)

private def toggler : Equiv.Perm (Slots s r) := Function.Involutive.toPerm toggle (by
  rintro (t | ⟨b, t⟩) <;> simp [toggle])

/-- Join the two cut occurrences of every stem vertex and fix precisely the rim junctures. -/
public def joinCorners (s r : Fin n → ℕ) (hr : ∀ i, 0 < r i) : Equiv.Perm (CutDart s r) :=
  (slotEquiv hr).symm.trans (toggler.trans (slotEquiv hr))

private theorem join_slot (hr : ∀ i, 0 < r i) (z : Slots s r) :
    joinCorners s r hr (fromSlot hr z) = fromSlot hr (toggle z) := by
  change (slotEquiv hr) (toggler ((slotEquiv hr).symm (slotEquiv hr z))) = _
  rw [Equiv.symm_apply_apply]; rfl

/-- Changing sheets at a sewn juncture twice returns to the original occurrence. -/
public theorem joinCorners_involutive (hr : ∀ i, 0 < r i) :
    Function.Involutive (joinCorners s r hr) := by
  intro d
  obtain ⟨z, rfl⟩ := (slotEquiv (s := s) hr).surjective d
  change joinCorners s r hr (joinCorners s r hr (fromSlot hr z)) = _
  rw [join_slot, join_slot]
  rcases z with t | ⟨b, t⟩ <;> simp [slotEquiv, toggle]

/-- Each actual rim juncture has no second occurrence at its vertex. -/
@[expose] public def rimCorner (s : Fin n → ℕ) (x : RimJunctures r) : CutDart s r :=
  ⟨x.1, .inr (.inr x.2.val)⟩

/-- Smoothing produces an actual route between true rim junctures. The same permutation takes
an endpoint back along the reversed route. -/
public theorem rim_turn_matching (hr : ∀ i, 0 < r i) (arc : Equiv.Perm (CutDart s r))
    (ha : Function.Involutive arc) : ∃ m : Equiv.Perm (RimJunctures r), Function.Involutive m ∧
      ∀ x, TurnRoute arc (joinCorners s r hr) (rimCorner s x) (rimCorner s (m x)) := by
  let e := slotEquiv (s := s) hr
  let j := joinCorners s r hr
  have hj : Function.Involutive j := joinCorners_involutive hr
  let embed (x : RimJunctures r) : {d // j d = d} :=
    ⟨rimCorner s x, join_slot hr (.inl x)⟩
  have inj : Function.Injective embed := fun x y h ↦ Sum.inl_injective
    (e.injective (congrArg Subtype.val h))
  have onto : Function.Surjective embed := by
    rintro ⟨d, hd⟩
    obtain ⟨z, rfl⟩ := e.surjective d
    have eq : toggle z = z := e.injective ((join_slot hr z).symm.trans hd)
    rcases z with t | ⟨b, t⟩
    · exact ⟨t, rfl⟩
    · cases b <;> simp [toggle] at eq
  let k := Equiv.ofBijective embed ⟨inj, onto⟩
  obtain ⟨m, hm, route⟩ := exists_turn_involution ha hj
  refine ⟨k.trans (m.trans k.symm), fun x ↦ ?_, fun x ↦ ?_⟩
  · change k.symm (m (k (k.symm (m (k x))))) = x
    rw [k.apply_symm_apply, hm, k.symm_apply_apply]
  · have eq := congrArg Subtype.val (k.apply_symm_apply (m (k x)))
    change TurnRoute arc j (k x).val (k (k.symm (m (k x)))).val
    rw [eq]; exact route (k x)

/-- Both occurrences at a bivalent juncture have the same source vertex in the sewn map. -/
public theorem joinCorners_source (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (d : CutDart s r) :
    sourceV hs hr (joinCorners s r hr d) = sourceV hs hr d := by
  have both (b : Bool) (i : Fin n) (j : Fin (s i + 1)) :
      sourceV hs hr (fromSlot hr (.inr (b, ⟨i, j⟩))) = alongStem hr i j := by
    cases b with
    | false => induction j using Fin.lastCases <;> simp [fromSlot, sourceV, alongStem]
    | true =>
      induction j using Fin.cases with
      | zero =>
        let base (k : Fin n) : SewnVertex s r := .inl ⟨k, ⟨0, hs k⟩⟩
        change base ((finRotate n).symm (finRotate n i)) = _
        rw [Equiv.symm_apply_apply]
        have h : alongStem hr i 0 = base i := Fin.snoc_castSucc _ _ (⟨0, hs i⟩ : Fin (s i))
        exact h.symm
      | succ k => rfl
  obtain ⟨z, rfl⟩ := (slotEquiv (s := s) hr).surjective d
  change sourceV hs hr (joinCorners s r hr (fromSlot hr z)) = _
  rw [join_slot]
  rcases z with q | ⟨b, ⟨i, j⟩⟩
  · rfl
  · exact (both (!b) i j).trans (both b i j).symm

/-- Pick the outward or rim representative of a sewn vertex. -/
@[expose] public def atVertex : SewnVertex s r → CutDart s r
  | .inl ⟨i, j⟩ => ⟨i, .inr (.inl (false, j))⟩
  | .inr ⟨i, j⟩ => ⟨i, .inr (.inr j)⟩

/-- Reading the source vertex and choosing its representative either fixes an occurrence or
changes it to its mate at a bivalent juncture. No third occurrence can be reached this way. -/
public theorem atVertex_source (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (d : CutDart s r) :
    atVertex (sourceV hs hr d) = d ∨ atVertex (sourceV hs hr d) = joinCorners s r hr d := by
  have left (i : Fin n) (k : Fin (s i + 1)) :
      let z := fromSlot hr (.inr (false, ⟨i, k⟩))
      atVertex (sourceV hs hr z) = z := by
    induction k using Fin.lastCases <;> simp [fromSlot, sourceV, atVertex]
  obtain ⟨z, rfl⟩ := (slotEquiv (s := s) hr).surjective d
  rcases z with ⟨i, t⟩ | ⟨b, ⟨i, k⟩⟩
  · exact Or.inl rfl
  · cases b
    · exact Or.inl (left i k)
    · right
      let z := fromSlot (s := s) hr (.inr (true, ⟨i, k⟩))
      change atVertex (sourceV hs hr z) = joinCorners s r hr z
      rw [← joinCorners_source hs hr z]
      change atVertex (sourceV hs hr (joinCorners s r hr (fromSlot hr _))) = _
      rw [join_slot]; exact left i k

/-- A true rim juncture is terminal for the smoothing permutation. -/
public theorem joinCorners_rim (hr : ∀ i, 0 < r i) (x : RimJunctures r) :
    joinCorners s r hr (rimCorner s x) = rimCorner s x := join_slot hr (.inl x)

variable {A : Type*}

private def colorAt (c : Bool) : List (Syllable A) → ℕ → Bool
  | [], _ => c
  | t :: _, 0 => t.1
  | _ :: l, i + 1 => colorAt c l i

private theorem colorAt_length (c : Bool) (l : List (Syllable A)) : colorAt c l l.length = c := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

private theorem colorAt_get (c : Bool) (l : List (Syllable A)) (i : Fin l.length) :
    colorAt c l i.val = (l.get i).1 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons t l ih => induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

private theorem Phase.colorAt_zero {b c : Bool} {l : List (Syllable A)} (h : Phase b l c) :
    colorAt c l 0 = b := by cases h <;> rfl

private theorem Phase.colorAt_succ {b c : Bool} {l : List (Syllable A)} (h : Phase b l c)
    (i : Fin l.length) : colorAt c l (i.val + 1) = !(l.get i).1 := by
  induction h with
  | nil => exact Fin.elim0 i
  | cons t h ih => induction i using Fin.cases with
    | zero => exact h.colorAt_zero
    | succ j => exact ih j

/-- At a nonterminal vertex the two representatives read opposite outgoing colors. This
includes the base of an empty original stem and the seam at the padded rim tip. -/
public theorem joinCorners_opposite {A : Type*} [Group A] (outer : Fin n → A)
    (st ri : Fin n → List (Syllable A)) (hst : ∀ i, Phase true (st i) false)
    (hri : ∀ i, Phase false (ri i) true) (hr : ∀ i, 0 < (ri i).length) :
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let j := joinCorners s r hr
    let lab := cutLabel outer st ri
    ∀ d, j d ≠ d → (lab (j d)).1 ≠ (lab d).1 := by
  intro s r j lab d hd
  let φ (i : Fin n) (k : Fin (s i + 1)) := colorAt false (st i) k.val
  have left (i : Fin n) (k : Fin (s i + 1)) :
      (lab (fromSlot hr (.inr (false, ⟨i, k⟩)))).1 = φ i k := by
    induction k using Fin.lastCases with
    | last =>
      rw [fromSlot_last (s := s) hr i]
      change ((ri i).get ⟨0, hr i⟩).1 = colorAt false (st i) (st i).length
      rw [colorAt_length, ← colorAt_get true]
      exact (hri i).colorAt_zero
    | cast k =>
      simp only [fromSlot, Fin.lastCases_castSucc]
      exact (colorAt_get false (st i) k).symm
  have right (i : Fin n) (k : Fin (s i + 1)) :
      (lab (fromSlot hr (.inr (true, ⟨i, k⟩)))).1 = !(φ i k) := by
    induction k using Fin.cases with
    | zero =>
      change false = !(colorAt false (st i) 0)
      rw [(hst i).colorAt_zero]; rfl
    | succ k =>
      change ((st i).get k).1 = !(colorAt false (st i) (k.val + 1))
      rw [(hst i).colorAt_succ k, Bool.not_not]
  obtain ⟨z, rfl⟩ := (slotEquiv (s := s) hr).surjective d
  change (lab (joinCorners s r hr (fromSlot hr z))).1 ≠ (lab (fromSlot hr z)).1
  rw [join_slot]
  rcases z with q | ⟨bit, ⟨i, k⟩⟩
  · exact (hd (join_slot hr (.inl q))).elim
  · cases bit
    · change (lab (fromSlot hr (.inr (true, ⟨i, k⟩)))).1 ≠ _
      rw [left, right]; cases φ i k <;> decide
    · change (lab (fromSlot hr (.inr (false, ⟨i, k⟩)))).1 ≠ _
      rw [right, left]; cases φ i k <;> decide

/-- Identify the vertex cycles with their actual sewn names, including the words' marked corners. -/
public theorem vertex_bijection {A : Type*} [Group A] {lab : CutDart s r → Syllable A}
    {arcs : List (Band (CutDart s r))} {fs : List (List (CutDart s r))}
    (layout : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) :
    ∃ v : Quotient (Equiv.Perm.SameCycle.setoid (namedVertexPerm s r arcs)) ≃ SewnVertex s r,
      (∀ j, v (Quotient.mk _ (.inr (.inl j))) = sourceV hs hr (pairing arcs j)) ∧
      ∀ o, v (Quotient.mk _ (.inr (.inr o))) = sourceV hs hr o.val := by
  have cov (d : CutDart s r) := List.mem_flatMap.mp (layout.cover.mem_iff.mpr (mem_cutDarts _ _ d))
  obtain ⟨v, onto, hj, he⟩ := named_vertex_projection hn hs hr arcs
    (layout.separate (cutDarts_nodup ..)) cov
  have count := (named_euler s r lab arcs fs layout hn hs hr).1
  have eq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (namedVertexPerm s r arcs))) =
      Nat.card (SewnVertex s r) := by
    calc _ = (∑ i, s i) + ∑ i, r i := count
         _ = _ := by simp [SewnVertex, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact ⟨Equiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).mpr ⟨onto, eq⟩), hj, he⟩

/-- Exterior dart arriving at the true rim juncture. -/
@[expose] public def exteriorCorner (s : Fin n → ℕ) (x : RimJunctures r) :
    PatchDart (stemBands s r) :=
  .inr (.inr ((borderNames s r).symm (.inr ⟨x.1, x.2.val⟩)))

/-- The actual boundary-to-boundary matching of the sewn diagram consists of neutral paths.
Outer gaps and the extra rim mark do not need arbitrary signs or arbitrary chords. -/
public theorem neutral_rim_matching {A : Type*} [Group A] {lab : CutDart s r → Syllable A}
    {arcs : List (Band (CutDart s r))} {fs : List (List (CutDart s r))}
    (layout : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) :
    let ss := stemBands s r
    let b := (cutDarts s r).formPerm
    let out := borderOrder s r
    ∃ m : Equiv.Perm (RimJunctures r), Function.Involutive m ∧
      (∀ x, TurnRoute (pairing arcs) (joinCorners s r hr) (rimCorner s x) (rimCorner s (m x))) ∧
      ∀ x, patchPath ss arcs (borderList s r) b out lab (exteriorCorner s x)
        (exteriorCorner s (m x)) := by
  intro ss b out
  let decPatch : DecidableEq (PatchDart ss) := patchDecEq ss
  let a := pairing arcs
  let j := joinCorners s r hr
  let R := patchPath ss arcs (borderList s r) b out lab
  have cov (d : CutDart s r) := List.mem_flatMap.mp (layout.cover.mem_iff.mpr (mem_cutDarts _ _ d))
  have sep := layout.separate (cutDarts_nodup ..)
  have sq : Function.Involutive a := by
    intro d
    obtain ⟨e, he, hd⟩ := cov d
    obtain ⟨h₁, h₂⟩ := pairing_pair sep he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp only [a, h₁, h₂]
  obtain ⟨v, vc, ve⟩ := vertex_bijection layout hn hs hr
  let corner (d : CutDart s r) : PatchDart ss := .inr (.inl (a d))
  have val (d : CutDart s r) : v (Quotient.mk _ (corner d)) = sourceV hs hr d :=
    (vc _).trans (congrArg (sourceV hs hr) (sq d))
  have hj (d : CutDart s r) : R (corner d) (corner (j d)) := NeutralPath.vertex
    (Quotient.exact (v.injective ((val d).trans ((joinCorners_source hs hr d).symm.trans
      (val (j d)).symm))))
  have hc (d : CutDart s r) : R (corner d) (corner (a d)) := by
    have hh := patch_chord_path ss arcs (borderList s r) b out lab sep (a d) (cov _)
    exact hh
  have hrim (x : RimJunctures r) : R (exteriorCorner s x) (corner (rimCorner s x)) := by
    apply NeutralPath.vertex
    apply Quotient.exact (s := Equiv.Perm.SameCycle.setoid (namedVertexPerm s r arcs))
    apply v.injective
    rw [val]
    exact (ve _).trans (congrArg (sourceV hs hr) (borderNames_rim s r x.1 x.2.val))
  obtain ⟨m, hm, route⟩ := rim_turn_matching hr a sq
  refine ⟨m, hm, route, fun x ↦ (hrim x).trans (NeutralPath.trans ?_ (hrim (m x)).symm)⟩
  have all {u t} (walk : TurnRoute a j u t) : R (corner u) (corner t) := by
    induction walk with
    | one d => exact hc d
    | cons d _ _ ih => exact (hc d).trans ((hj (a d)).trans ih)
  exact all (route x)

/-- For phased section spellings, every smoothed pair is neutral on the same sewn surface
and its outgoing syllables have opposite colors. Thus the matching has no fixed points. -/
public theorem colored_rim_matching [Group A] (outer : Fin n → A)
    (st ri : Fin n → List (Syllable A))
    (hn : 0 < n) (hst : ∀ i, Phase true (st i) false) (hri : ∀ i, Phase false (ri i) true)
    (hs : ∀ i, 0 < (st i).length) (hr : ∀ i, 0 < (ri i).length) :
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let lab := cutLabel outer st ri
    ∀ arcs fs, EarLayout lab (cutDarts s r) arcs fs →
      ∃ m : Equiv.Perm (RimJunctures r), Function.Involutive m ∧
        (∀ x, (lab (rimCorner s (m x))).1 ≠ (lab (rimCorner s x)).1) ∧
        ∀ x, patchPath (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm
          (borderOrder s r) lab (exteriorCorner s x) (exteriorCorner s (m x)) := by
  intro s r lab arcs fs layout
  obtain ⟨m, hm, hroute, hp⟩ := neutral_rim_matching layout hn hs hr
  refine ⟨m, hm, fun x ↦ (hroute x).opposite (fun d ↦ (lab d).1) ?_
    (joinCorners_opposite outer st ri hst hri hr), hp⟩
  intro d
  obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp (layout.cover.mem_iff.mpr (mem_cutDarts _ _ d))
  obtain ⟨h₁, h₂⟩ := pairing_pair (layout.separate (cutDarts_nodup ..)) he
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [h₁]; exact (layout.opposite e he).symm
  · rw [h₂]; exact layout.opposite e he

private def skipMark (k : ℕ) : {j : Fin (k + 1) // 0 < j.val} ≃ Fin k where
  toFun j := ⟨j.val.val - 1, by have h := j.val.isLt; have p := j.property; omega⟩
  invFun j := ⟨j.succ, Nat.zero_lt_succ _⟩
  left_inv j := Subtype.ext (Fin.ext (by have p := j.property; dsimp; omega))
  right_inv j := Fin.ext rfl

/-- Exactly `|w|` junctures per winding, counted with multiplicity on the actual smoothed rims. -/
public theorem rimJunctures_card [Group A] (w : List (Syllable A)) (k : Fin n → ℤ) :
    Nat.card (RimJunctures fun i ↦ (paddedRim w (k i)).length) =
      (∑ i, (k i).natAbs) * w.length := by
  have len (i : Fin n) : (paddedRim w (k i)).length = (k i).natAbs * w.length + 1 := by
    by_cases hi : k i < 0 <;>
      simp [paddedRim, hi, powerSpelling, List.length_flatten, reverseSpelling]
  have eq := funext len
  rw [eq]
  rw [Nat.card_congr (Equiv.sigmaCongrRight fun i ↦ skipMark ((k i).natAbs * w.length))]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_mul]

end MathlibExt.GroupTheory.WiegoldNormalRank
