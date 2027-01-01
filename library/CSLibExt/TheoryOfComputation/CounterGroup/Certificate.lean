/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Actions

/-!
# Compatible pairs in the permutation representation

The frame of slot permutations satisfies the hypotheses for transfer to finite presentations.
-/

@[expose] public noncomputable section

namespace CounterGroup.Model

open MulAut Subgroup Cslib.Decidability Function

private theorem op_inv (s : Slot) (d e : Bool) :
    (op s d e)⁻¹ = diag (update 1 s (unit (if e then arg d + 1 else arg d))) := by
  rw [op, diag_scale, ← diag_inv]
  congr 1; funext r
  by_cases h : r = s <;> simp [h]

private theorem b_triangle (s : Slot) (d : Bool) (a : R) :
    Triangle (op s d false)⁻¹ (op s d true)⁻¹ (move s a) := by
  unfold Triangle
  rw [op_inv, op_inv, diag_move, diag_move, update_self, update_self, ← move_mul]
  simp only [↓reduceIte, Bool.false_eq_true, unit_add, add_mul, one_mul, add_comm a]

private theorem s_triangle (i : ℕ) (b d : Bool) (a : R) :
    Triangle (Frame.sign (!b) (op (i,b) d false)) (Frame.sign (!b) (op (i,b) d true))
      (shear i a) := by
  cases b
  · change conj (op _ _ _)⁻¹ _ = _ * conj (op _ _ _)⁻¹ _
    rw [op_inv, op_inv, diag_shear, diag_shear, ← shear_mul]
    simp [-unit_val, add_mul, add_comm a]
  · unfold Triangle
    simp only [Frame.sign, Bool.not_true, Bool.false_eq_true, ↓reduceIte, op, diag_scale,
      diag_shear, ← shear_mul]
    simp [-unit_val, mul_add, add_comm a]

private theorem q_triangle {l : List ℕ} (hd : l.Nodup) {i : ℕ} (hi : i ∈ l)
    (v : ℕ → Bool) (f : Contents → K) (d : Bool) :
    Triangle (op (i,v i) d false) (op (i,v i) d true) (state l v f) := by
  unfold Triangle op state
  rw [onSlots_plus, onSlots_plus, ← plus_add]
  congr 1
  funext w
  change extend l (inputs v (update w (i,v i) ((unit (arg d + 1) : R) * w (i,v i)))) f =
    extend l (inputs v w) f +
    extend l (inputs v (update w (i,v i) ((unit (arg d) : R) * w (i,v i)))) f
  rw [input_change, input_change, unit_add, add_mul, one_mul, read_add, add_comm (read _),
    extend_add hd hi]
  exact congrArg (· + _) (congrArg (fun z => extend l z f) (update_eq_self i (inputs v w)))

variable {p : List CounterInstr}

private theorem b_pair (i : Axis p) (a : Bool) (k : Axis p) (b : Bool) :
    (frame p).Pair (move (i,a) (-1)) (move (k,b) (-1)) := by
  constructor
  · intro g hg; obtain ⟨w,rfl⟩ := shape hg; rw [diag_move]; exact moves _ _ _ _
  intro r c d
  refine ⟨true, ?_⟩
  change Compatible (op (r.val,c) d false)⁻¹ (op (r.val,c) d true)⁻¹ _ _
  by_cases e : (r.val,c) = (i.val,a)
  · by_cases e' : (r.val,c) = (k.val,b)
    · rw [← e, ← e']; exact Or.inr (.inr ⟨b_triangle _ _ _, b_triangle _ _ _⟩)
    · exact Or.inr (.inl ⟨(op_move e' _ _ _).inv_left, (op_move e' _ _ _).inv_left⟩)
  · exact Or.inl ⟨(op_move e _ _ _).inv_left, (op_move e _ _ _).inv_left⟩

private theorem s_pair (i k : Axis p) :
    (frame p).Pair (shear i 1) (shear k 1) := by
  constructor
  · intro g hg; obtain ⟨w,rfl⟩ := shape hg; rw [diag_shear]; exact shears _ _ _ _
  intro r c d
  have fix (j : Axis p) (hne : r ≠ j) (e : Bool) :
      Commute (Frame.sign (!c) (op (r,c) d e)) (shear j 1) := by
    have h := op_shear (show r.val ≠ j.val from fun a => hne (Subtype.ext a)) c d e
    unfold Frame.sign
    split
    · exact h.inv_left
    · exact h
  refine ⟨!c, ?_⟩
  by_cases e : r = i
  · by_cases e' : r = k
    · subst i; subst k; exact Or.inr (.inr ⟨s_triangle _ _ _ _, s_triangle _ _ _ _⟩)
    · exact Or.inr (.inl ⟨fix k e' _, fix k e' _⟩)
  · exact Or.inl ⟨fix i e _, fix i e _⟩

private theorem q_pair (i j : Fin p.length) (v w : Axis p → Bool) :
    (frame p).Pair ((frame p).q i v) ((frame p).q j w) := by
  constructor
  · intro g hg
    obtain ⟨u,rfl⟩ := shape hg
    simp only [frame, state, diag_plus]; exact plus_commute _ _
  intro r c d
  refine ⟨false, ?_⟩
  by_cases e : c = color v r
  · by_cases e' : c = color w r
    · right; right
      constructor
      · rw [e]; exact q_triangle (l := axes p) (List.nodup_dedup _) r.property _ _ _
      · rw [e']; exact q_triangle (l := axes p) (List.nodup_dedup _) r.property _ _ _
    · exact Or.inr (.inl ⟨op_state e' _ _ _ _, op_state e' _ _ _ _⟩)
  · exact Or.inl ⟨op_state e _ _ _ _, op_state e _ _ _ _⟩

private theorem bq_pair (i : Axis p) (a : Bool) (j : Fin p.length) (v : Axis p → Bool)
    (ha : a ≠ v i) : (frame p).Pair ((frame p).b i a) ((frame p).q j v) := by
  have hn : a ≠ color v i := by rwa [color_val]
  constructor
  · intro g hg
    obtain ⟨u,rfl⟩ := shape hg
    have h := commute_conj_flip (t := (diag u)⁻¹) (y := (frame p).b i a)
      (x := (frame p).q j v) (by
        rw [← diag_inv, show (frame p).b i a = move (i,a) (-1) by rfl, diag_move]
        exact (move_state hn _ _ _).symm)
    rwa [inv_inv] at h
  intro r c d
  refine ⟨false, ?_⟩
  by_cases e : (r.val,c) = (i.val,a)
  · obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have er : r = i := Subtype.ext e₁
    subst r; subst c
    exact Or.inr (.inl ⟨op_state hn _ _ _ _, op_state hn _ _ _ _⟩)
  · exact Or.inl ⟨op_move e _ _ _, op_move e _ _ _⟩

private theorem shear_state (i : Axis p) (j : Fin p.length) (v : Axis p → Bool) :
    conj ((frame p).s i) ((frame p).q j v) =
      if v i = false then (frame p).q j v * (frame p).q j (update v i true)
      else (frame p).q j v := by
  simp only [frame, state, shear, onSlots_plus]
  split
  next h =>
    rw [← plus_add]
    congr 1
    funext w
    have e : color v i = false := by rw [color_val, h]
    have e' : color (update v i true) i = true := by simp
    apply extend_add_at (l := axes p) (List.nodup_dedup _) i.property
    · simp [inputs, e, e', sub_eq_add_neg, neg_R]
    · intro k hk; simp [inputs, hk]
    · intro k hk
      have hv : color (update v i true) k = color v k := by
        unfold color
        split
        next h => exact update_of_ne (show (⟨k,h⟩ : Axis p) ≠ i by
          rintro he; exact hk (congrArg Subtype.val he)) _ _
        · rfl
      simp [inputs, hk, hv]
  next h =>
    congr 1
    funext w
    apply extend_congr
    intro k _
    by_cases e : k = i.val
    · subst k; simp [inputs, h]
    · simp [inputs, e]

theorem certified (p : List CounterInstr) : (frame p).Certified where
  torus := abelianT p
  bb := b_pair
  ss := s_pair
  qq := fun i a k b => q_pair i k a b
  squareB := fun _ _ => move_inv _ _
  squareS := fun _ => shear_inv _ _
  alignB := by
    intro i k a
    apply aligned i _ a
    intro d e; exact op_move (by simp) d e _
  alignQ := by
    intro i j v
    apply aligned i _ (color v i)
    intro d e; exact op_state (by simp) d e _ _
  trans := by
    intro i k a
    simpa only [frame, Subtype.val_inj] using shear_move i.val k.val a
  changeQ := shear_state
  separate := bq_pair

end CounterGroup.Model
