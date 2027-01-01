/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Tails
import Mathlib.Tactic.Ring

/-!
# Two tracks with a pair of trits

Only the first track moves under grid steps and lamps. A triangular affine transformation
of the two trits reads both earlier tracks but changes neither of them. Its translations
are ternary linear combinations of the probe indicators.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

/-- A finite linear combination of indices. -/
abbrev Vec (C : Type) := Index C →₀ ZMod 3

/-- A letter has two independently delimited tracks and two ternary coordinates. -/
abbrev Letter (C : Type) := Option (Digit C) × Option (Digit C) × ZMod 3 × ZMod 3

/-- A permutation of finite words in this alphabet. -/
abbrev Perm (C : Type) := Equiv.Perm (List (Letter C))

variable {C : Type} [DecidableEq C]

/-- The input side of a comparison. -/
def input (w : List (Letter C)) := (w.map Prod.snd).map Prod.fst

/-- The pulse on the two tracks, evaluated before the next letter. -/
noncomputable def readPulse (w : List (Letter C)) : Vec C →ₗ[ZMod 3] ZMod 3 :=
  pulse probe (w.map Prod.fst) (input w)

/-- Reindex the coefficients by a permutation of indices. -/
noncomputable def push (σ : Equiv.Perm (Index C)) : Vec C ≃ₗ[ZMod 3] Vec C :=
  Finsupp.domLCongr σ

omit [DecidableEq C] in
/-- By `Finsupp.domLCongr_single`, move a single coefficient to the permuted index. -/
theorem push_single (σ : Equiv.Perm (Index C)) (i : Index C) (a : ZMod 3) :
    push σ (Finsupp.single i a) = Finsupp.single (σ i) a := Finsupp.domLCongr_single ..

/-- An elementary step acts blockwise on the first track. -/
def changeTrack (s : Step C) : List (Letter C) → List (Letter C) := onFirst (reset (block s))

/-- A track operation updates just the first projection. -/
theorem first_change (s : Step C) (w : List (Letter C)) :
    (changeTrack s w).map Prod.fst = reset (block s) (w.map Prod.fst) :=
  first_onFirst (length_reset (length_block s)) w

/-- The complementary track and the trits are copied. -/
theorem rest_change (s : Step C) (w : List (Letter C)) :
    (changeTrack s w).map Prod.snd = w.map Prod.snd :=
  second_onFirst (length_reset (length_block s)) w

/-- The reverse step acts as a left inverse on the paired tracks. -/
theorem change_back (s : Step C) (w : List (Letter C)) :
    changeTrack (back s) (changeTrack s w) = w := by
  symm
  unfold changeTrack at *
  rw [onFirst, first_onFirst (length_reset (length_block s)),
    second_onFirst (length_reset (length_block s)), reset_comp, block_back, reset_id]
  exact List.zip_of_prod rfl rfl

/-- Permutation realizing an elementary change of the first track. -/
def track (s : Step C) : Perm C where
  toFun := changeTrack s
  invFun := changeTrack (back s)
  left_inv := change_back s
  right_inv w := by simpa using change_back (back s) w

/-- The inverse permutation corresponds to the opposite step. -/
theorem track_inv (s : Step C) : (track s)⁻¹ = track (back s) := Equiv.Perm.ext fun _ => rfl

/-- A track step preserves lengths. -/
@[simp] theorem length_track (s : Step C) (w : List (Letter C)) : (track s w).length = w.length :=
  length_onFirst (length_reset (length_block s)) w

/-- Pulse covariance for the full word action. -/
theorem read_track (s : Step C) (w : List (Letter C)) (r : Vec C) :
    readPulse (track s w) (push (action s) r) = readPulse w r := by
  change pulse probe ((changeTrack s w).map Prod.fst)
    (((changeTrack s w).map Prod.snd).map Prod.fst) _ = _
  rw [first_change, rest_change]
  have hi : Function.LeftInverse (block (back s)) (block s) := fun x => congrFun (block_back s) x
  exact pulse_covariant probe (action s) (block s) hi.injective (block_action s) _ _ r

/-- Apply the triangular transformation at every letter, using only earlier track values. -/
noncomputable def draw (t : ZMod 3) (r s : Vec C) : List (Letter C) → List (Letter C) :=
  List.reverseRec (motive := fun _ => List (Letter C)) [] fun w a out =>
    out ++ [(a.1, a.2.1, a.2.2.1 + t * a.2.2.2 + readPulse w r, a.2.2.2 + readPulse w s)]

/-- Acting on the empty word gives the empty word. -/
@[simp] theorem draw_nil (t : ZMod 3) (r s : Vec C) : draw t r s [] = [] := by simp [draw]

/-- The next pair of trits is updated using the pulse at the preceding word. -/
theorem draw_snoc (t : ZMod 3) (r s : Vec C) (w : List (Letter C)) (a : Letter C) :
    draw t r s (w ++ [a]) = draw t r s w ++
      [(a.1, a.2.1, a.2.2.1 + t * a.2.2.2 + readPulse w r, a.2.2.2 + readPulse w s)] := by
  simp only [draw, List.reverseRec_concat]

private theorem tracks_draw (t : ZMod 3) (r s : Vec C) (w : List (Letter C)) :
    (draw t r s w).map Prod.fst = w.map Prod.fst ∧ input (draw t r s w) = input w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [draw_snoc]
    simp only [input, List.map_append, List.map_singleton] at ih ⊢
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Affine trit operations do not affect any pulse. -/
@[simp] theorem read_draw (t : ZMod 3) (r s : Vec C) (w : List (Letter C)) :
    readPulse (draw t r s w) = readPulse w := by
  unfold readPulse
  rw [(tracks_draw t r s w).1, (tracks_draw t r s w).2]

/-- No translation and zero shear act trivially. -/
@[simp] theorem draw_zero (w : List (Letter C)) : draw 0 0 0 w = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => simp [draw_snoc, ih]

/-- Composition includes the effect of the outer shear on the inner second translation. -/
theorem draw_comp (t u : ZMod 3) (r s v z : Vec C) (w : List (Letter C)) :
    draw t r s (draw u v z w) = draw (t + u) (r + v + t • z) (s + z) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [draw_snoc, ih, read_draw, map_add, map_smul, smul_eq_mul]
    simp only [List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    constructor <;> ring

/-- Triangular affine permutation with constant shear and two pulse translations. -/
noncomputable def affine (t : ZMod 3) (r s : Vec C) : Perm C where
  toFun := draw t r s
  invFun := draw (-t) (-r + t • s) (-s)
  left_inv w := by rw [draw_comp]; simp [neg_smul, add_right_comm]
  right_inv w := by rw [draw_comp]; simp [smul_neg, ← add_assoc]

/-- The product law for the trit permutations. -/
theorem affine_mul (t u : ZMod 3) (r s v z : Vec C) :
    affine t r s * affine u v z = affine (t + u) (r + v + t • z) (s + z) :=
  Equiv.Perm.ext fun w => draw_comp t u r s v z w

/-- The zero parameters give the identity permutation. -/
@[simp] theorem affine_zero : affine 0 0 0 = (1 : Perm C) := Equiv.Perm.ext draw_zero

/-- The inverse affine transformation. -/
theorem affine_inv (t : ZMod 3) (r s : Vec C) :
    (affine t r s)⁻¹ = affine (-t) (-r + t • s) (-s) := Equiv.Perm.ext fun _ => rfl

/-- An affine trit transformation preserves lengths. -/
@[simp] theorem length_affine (t : ZMod 3) (r s : Vec C) (w : List (Letter C)) :
    (affine t r s w).length = w.length := by
  change (draw t r s w).length = w.length
  simpa using congrArg List.length (tracks_draw t r s w).1

private theorem track_snoc (s : Step C) (w : List (Letter C)) (a : Letter C) :
    ∃ b, track s (w ++ [a]) = track s w ++ [(b, a.2)] := by
  have hp := prefix_reset (prefix_probe (action s home)) (w.map Prod.fst) [a.1]
  have hb : probe (action s home) = block s := by
    simpa only [probe_home, Function.comp_id] using (block_action s home).symm
  rw [hb] at hp
  obtain ⟨v, hv⟩ := hp
  have he := congrArg List.length hv
  simp only [List.length_append, length_reset (length_block s)] at he
  have hv1 : v.length = 1 := Nat.add_left_cancel he
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv1
  refine ⟨b, ?_⟩
  change onFirst (reset (block s)) _ = onFirst (reset (block s)) _ ++ _
  simp only [onFirst, List.map_append, List.map_singleton, ← hv]
  rw [List.zip_append (by simp [length_reset (length_block s)])]
  rfl

/-- A track step transports both translations, leaving the shear unchanged. -/
theorem track_affine (a : Step C) (t : ZMod 3) (r s : Vec C) :
    track a * affine t r s = affine t (push (action a) r) (push (action a) s) * track a := by
  apply Equiv.Perm.ext
  intro w
  change track a (draw t r s w) = draw _ _ _ (track a w)
  induction w using List.reverseRecOn with
  | nil =>
    have he : track a [] = [] := List.eq_nil_of_length_eq_zero (length_track a [])
    simp [he]
  | append_singleton w l ih =>
    rw [draw_snoc]
    obtain ⟨b, hb⟩ := track_snoc a w l
    obtain ⟨c, hc⟩ := track_snoc a (draw t r s w)
      (l.1, l.2.1, l.2.2.1 + t * l.2.2.2 + readPulse w r, l.2.2.2 + readPulse w s)
    have hfst (u : List (Letter C)) : (track a u).map Prod.fst = reset (block a) (u.map Prod.fst) :=
      first_change a u
    have e₁ := congrArg (List.map Prod.fst) hb
    have e₂ := congrArg (List.map Prod.fst) hc
    simp only [hfst, List.map_append, List.map_singleton, (tracks_draw t r s w).1] at e₁ e₂
    have eq : b = c := (List.cons.inj (List.append_cancel_left (e₁.symm.trans e₂))).1
    rw [hc, ih, hb, draw_snoc, read_track, read_track, eq]

/-- With no shear or second translation, equality of the permutations forces equality of
first translation parameters. The proof tests the next trit after all track prefixes. -/
theorem affine_injective (r s : Vec C) (h : affine 0 r 0 = affine 0 s 0) : r = s := by
  apply sub_eq_zero.mp
  apply pulse_faithful probe probe_injective length_probe
  intro x y hxy
  let w : List (Letter C) := x.zip (y.map fun b => (b, (0, 0)))
  have hx : w.map Prod.fst = x := List.map_fst_zip (by simp [hxy])
  have hy : input w = y := by
    unfold input w
    rw [List.map_snd_zip (by simp [hxy])]
    simp [Function.comp_def]
  have he := DFunLike.congr_fun h (w ++ [(none, none, 0, 0)])
  change draw 0 r 0 _ = draw 0 s 0 _ at he
  rw [draw_snoc, draw_snoc] at he
  have hl (v : Vec C) : (draw 0 v 0 w).length = w.length := length_affine 0 v 0 w
  have hh := List.append_inj_right he (by rw [hl, hl])
  rw [map_sub, sub_eq_zero]
  simpa [readPulse, hx, hy] using hh

end Cslib.FiniteStateConjugacy
