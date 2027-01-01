/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Wreath
public import MathlibExt.GroupTheory.PeriodicStabilizer.Turn

/-!
# Relative girth over a finite group

Use the group of functions on all assignments of letters to the
separating group. Two evaluation functions in a regular wreath product
supply the new generators. At a fixed coordinate each occurrence reads
a signed letter indexed by the coordinate at that point. For adjacent
occurrences, equality of these indices requires equality of the two
intervening twists.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open RegularWreathProduct

variable {G H D : Type} [Group G] [Group H]

private abbrev Test (H G : Type) := (H × Bool → G) → G

private def letter (i : Bool) : Test H G ≀ᵣ H := ⟨fun x f => f (x, i), 1⟩

private def signed (i b : Bool) : Test H G ≀ᵣ H :=
  cond b (letter i) (letter i)⁻¹

private def record (f g : D → H) (i b : D → Bool) (p : H) : List D → List ((H × Bool) × Bool)
  | [] => []
  | x :: l => ((f x * p, i x), b x) :: record f g i b ((g x)⁻¹ * (f x * p)) l

private theorem record_length (f g : D → H) (i b : D → Bool) (p : H) (l : List D) :
    (record f g i b p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [record, ih]

private theorem eval_record (f g : D → H) (i b : D → Bool) (p : H) (l : List D)
    (a : H × Bool → G) :
    ((l.map fun d => (inl (f d))⁻¹ * signed (i d) (b d) * inl (g d)).prod :
      Test H G ≀ᵣ H).left p a = FreeGroup.Lift.aux a (record f g i b p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    have e := ih ((g x)⁻¹ * (f x * p))
    cases h : b x <;>
      simpa [FreeGroup.Lift.aux, signed, letter, h, record, mul_assoc] using e

private theorem record_reduced (f g : D → H) (i b : D → Bool) (p : H) (l : List D)
    (good : ∀ x y, ∀ u v : List D, l = u ++ x :: y :: v → g x = f y → i x = i y → b x = b y) :
    FreeGroup.IsReduced (record f g i b p l) := by
  induction l generalizing p with
  | nil => exact .nil
  | cons x l ih =>
    have tail := ih ((g x)⁻¹ * (f x * p))
      (fun a c u v e => good a c (x :: u) v (by rw [e, List.cons_append]))
    cases l with
    | nil => exact .singleton
    | cons y l =>
      refine FreeGroup.isReduced_cons_cons.mpr ⟨?_, tail⟩
      intro eq
      have eq' : (f x * p, i x) = (f y * ((g x)⁻¹ * (f x * p)), i y) := eq
      obtain ⟨e, r⟩ := Prod.mk.inj eq'
      have h : f y * (g x)⁻¹ = 1 := mul_right_cancel
        (show f y * (g x)⁻¹ * (f x * p) = 1 * (f x * p) by rw [mul_assoc, one_mul, e.symm])
      exact good x y [] l rfl (mul_inv_eq_one.mp h).symm r

private theorem cancellation (sep : Separates G 12) (f g : D → H) (i b : D → Bool)
    (l : List D) (ne : l ≠ []) (len : l.length ≤ 12)
    (eq : ((l.map fun d => (inl (f d))⁻¹ * signed (i d) (b d) * inl (g d)).prod :
      Test H G ≀ᵣ H) = 1) :
    ∃ x y, ∃ u v : List D, l = u ++ x :: y :: v ∧ g x = f y ∧ i x = i y ∧ b x ≠ b y := by
  by_contra! no
  have red := record_reduced f g i b 1 l no
  have pos : record f g i b 1 l ≠ [] := by
    intro h
    have e := record_length f g i b 1 l
    rw [h, List.length_nil] at e
    exact ne (List.length_eq_zero_iff.mp e.symm)
  obtain ⟨a, ha⟩ := sep _ _ pos (by rwa [record_length]) red
  exact ha (by rw [← eval_record, eq]; rfl)

private theorem wreath_short (sep : Separates G 12) :
    Short (inl : H →* Test H G ≀ᵣ H)
      (fun x => x = letter false ∨ x = (letter false)⁻¹ ∨
        x = letter true ∨ x = (letter true)⁻¹) := by
  classical
  intro D r f g l ne len raw eq
  have choice (x) : ∃ i b, x ∈ l → r x = signed i b := by
    by_cases h : x ∈ l
    · rcases raw x h with e | e | e | e
      · exact ⟨false, true, fun _ => e⟩
      · exact ⟨false, false, fun _ => e⟩
      · exact ⟨true, true, fun _ => e⟩
      exact ⟨true, false, fun _ => e⟩
    exact ⟨false, false, fun k => (h k).elim⟩
  choose i b e using choice
  have same : l.map (fun x => (inl (f x))⁻¹ * signed (i x) (b x) * inl (g x) : D → Test H G ≀ᵣ H) =
      l.map (fun x => (inl (f x))⁻¹ * r x * inl (g x)) :=
    List.map_inj_left.mpr fun x hx => by rw [e x hx]
  obtain ⟨x, y, u, v, h, m, k, o⟩ := cancellation sep f g i b l ne len (by rw [same, eq])
  refine ⟨x, y, u, v, h, ?_, m⟩
  rw [e x (by rw [h]; simp), e y (by rw [h]; simp), k]
  rw [Bool.eq_not_of_ne o]
  cases b y <;> simp [signed]

private theorem distinct_signs (sep : Separates G 12) (i : Bool) :
    (letter i : Test H G ≀ᵣ H)⁻¹ ≠ letter i := by
  obtain ⟨f, h⟩ := sep Unit [((), true), ((), true)] (by simp) (by decide) (by simp)
  intro eq
  have e := congrArg (fun x : Test H G ≀ᵣ H => x.left 1 (fun _ => f ())) eq
  have inv : (f ())⁻¹ = f () := by simpa [letter] using e
  apply h
  simp only [FreeGroup.Lift.aux, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Bool.cond_true]
  simpa only [inv] using inv_mul_cancel (f ())

private theorem distinct_letters (sep : Separates G 12) :
    (letter true : Test H G ≀ᵣ H) ≠ letter false ∧
      (letter true : Test H G ≀ᵣ H) ≠ (letter false)⁻¹ := by
  obtain ⟨f, h⟩ := sep Unit [((), true)] (by simp) (by decide) (by simp)
  have ne : f () ≠ 1 := by simpa [FreeGroup.Lift.aux] using h
  let eval (x : Test H G ≀ᵣ H) := x.left 1 (fun z => if z.2 then f () else 1)
  constructor <;> intro e <;> exact ne (by simpa [eval, letter] using congrArg eval e)

/-- A finite group with no nonidentity square root of one embeds in a finite group
with the same property admitting four distinct signed letters (two elements and
their inverses) with relative girth greater than twelve over the embedded group.
-/
theorem finite_girth (H : Type) [Group H] [Finite H] (odd : ∀ x : H, x * x = 1 → x = 1) :
    ∃ (B : Type) (_ : Group B) (_ : Finite B) (j : H →* B) (u v : B),
      Function.Injective j ∧ (∀ x : B, x * x = 1 → x = 1) ∧
      u⁻¹ ≠ u ∧ v⁻¹ ≠ v ∧ v ≠ u ∧ v ≠ u⁻¹ ∧
      Short j (fun x => x = u ∨ x = u⁻¹ ∨ x = v ∨ x = v⁻¹) := by
  classical
  obtain ⟨G, _, _, sq, sep⟩ := short_separation 12 le_rfl
  have no_two (x : Test H G) (e : x * x = 1) : x = 1 :=
    funext fun f => sq (x f) (congrFun e f)
  exact ⟨Test H G ≀ᵣ H, inferInstance, inferInstance, inl, letter false, letter true,
    fun _ _ e => congrArg RegularWreathProduct.right e, wreath_square no_two odd,
    distinct_signs sep _, distinct_signs sep _, (distinct_letters sep).1,
    (distinct_letters sep).2, wreath_short sep⟩

end MathlibExt.GroupTheory.PeriodicStabilizer
