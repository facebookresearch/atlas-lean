/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Varieties
import CSLibExt.Computability.Languages.Congruences.Regularity
import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Schützenberger's theorem, converse direction

Consider right multiplication on a set of states in an aperiodic monoid. We work with
prefix codes rather than just letters, so we can change the unit of input during the
proof. Mark all codewords `C` inducing one particular nonidentity transformation and
write `B` for the remaining codewords. Reading just `B` uses fewer monoid elements.
Reading whole blocks `B∗ * C` takes us into a smaller state set, because an aperiodic
surjection must be the identity. These are the two steps of the induction.

## References

The statement credits [M. P. Schützenberger, *On finite monoids having only trivial
subgroups* (pp. 190–194)][schutzenberger1965finite] (not read; unverified). The proof
here uses only the prefix-code argument above.
-/

open scoped Computability
open InformationTheory

namespace Cslib.Language.SchutzenbergerConverseWanted

variable {α : Type} {T B C : Language α}

private theorem sf_diff (hB : IsStarFree B) (hC : IsStarFree C) : IsStarFree (B - C) := by
  rw [show B - C = (Bᶜ + C)ᶜ by
    ext w
    change (w ∈ B ∧ w ∉ C) ↔ ¬(w ∉ B ∨ w ∈ C)
    simp]
  exact (hB.compl.union hC).compl

private theorem sf_union {ι : Type} [Finite ι] (S : Set ι) (L : ι → Language α)
    (h : ∀ i ∈ S, IsStarFree (L i)) : IsStarFree {w | ∃ i ∈ S, w ∈ L i} := by
  classical
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    rw [show ({w | ∃ i ∈ (∅ : Set ι), w ∈ L i} : Language α) = (0 : Language α) by
      apply Language.ext
      intro w
      exact ⟨fun ⟨_, h, _⟩ => h.elim, fun h => (Language.notMem_zero _ h).elim⟩]
    exact .empty
  | @insert i S _ _ ih =>
    rw [show ({w | ∃ j ∈ insert i S, w ∈ L j} : Language α) =
        L i + (show Language α from {w | ∃ j ∈ S, w ∈ L j}) by
      ext w
      change (∃ j ∈ insert i S, w ∈ L j) ↔ w ∈ L i ∨ ∃ j ∈ S, w ∈ L j
      simp]
    exact (h i (Set.mem_insert _ _)).union (ih fun j hj => h j (Set.mem_insert_of_mem _ hj))

private def letters (α : Type) : Language α := {w | ∃ a : α, w = [a]}

private theorem sf_letters [Finite α] : IsStarFree (letters α) := by
  simpa only [letters, Set.mem_univ, true_and, Language.mem_singleton] using
    sf_union Set.univ (fun a : α => ({[a]} : Language α)) (fun a _ => .singleton a)

private theorem letters_star : (letters α)∗ = (0 : Language α)ᶜ := by
  ext w
  refine ⟨fun _ => Language.notMem_zero _, fun _ => ?_⟩
  clear * - w
  induction w with
  | nil => exact Language.nil_mem_kstar _
  | cons a w ih =>
    exact (mul_kstar_le_kstar (a := letters α))
      (Language.append_mem_mul (a := [a]) ⟨a, rfl⟩ ih)

private theorem sf_one [Finite α] : IsStarFree (1 : Language α) := by
  rw [show (1 : Language α) = (letters α * (0 : Language α)ᶜ)ᶜ by
    ext w
    constructor
    · intro hw h
      obtain ⟨u, ⟨a, rfl⟩, v, _, he⟩ := Language.mem_mul.mp h
      rw [(Language.mem_one _).mp hw] at he
      cases he
    · intro hw
      cases w with
      | nil => exact Language.nil_mem_one
      | cons a t => exact (hw (Language.append_mem_mul (a := [a]) ⟨a, rfl⟩
          (Language.notMem_zero t))).elim]
  exact (sf_letters.concat IsStarFree.empty.compl).compl

/-! ## Cutting at marked codewords -/

private theorem star_split (h : T = B + C) : T∗ = (B∗ * C)∗ * B∗ := by
  have hB : B∗ ≤ T∗ := kstar_mono (by rw [h]; exact le_self_add)
  have hC : C ≤ T := by rw [h]; exact le_add_self
  have hE : B∗ * C ≤ T∗ := by grw [hB, hC, kstar_mul_le_kstar]
  apply le_antisymm
  · apply kstar_le_of_mul_le_left
    · grw [← one_le_kstar (a := B∗ * C), ← one_le_kstar (a := B), one_mul]
    · rw [h, mul_add, add_le_iff, mul_assoc, mul_assoc]
      constructor
      · grw [kstar_mul_le_kstar]
      · grw [kstar_mul_le_kstar]
        exact le_mul_of_one_le_right' one_le_kstar
  · grw [hE, hB, kstar_idem, kstar_mul_kstar]

private theorem star_blocks (h : T = B + C) : (B∗ * C)∗ = 1 + T∗ * C := by
  rw [star_split h, mul_assoc, one_add_kstar_mul]

/-- In a prefix code, avoiding marked factors is exactly using only unmarked codewords. -/
private theorem star_delete (hp : IsPrefixFree T) (hn : [] ∉ T) (hc : C ≤ T) :
    (T - C)∗ = T∗ - T∗ * C * T∗ := by
  ext w
  constructor
  · intro hw
    obtain ⟨xs, rfl, hx⟩ := Language.mem_kstar.mp hw
    refine ⟨Language.join_mem_kstar (fun x h => (hx x h).1), ?_⟩
    intro h
    obtain ⟨u, hu₀, v, hv, he⟩ := Language.mem_mul.mp h
    obtain ⟨u, hu, c, hC, rfl⟩ := Language.mem_mul.mp hu₀
    obtain ⟨ys, rfl, hy⟩ := Language.mem_kstar.mp hu
    obtain ⟨zs, rfl, hz⟩ := Language.mem_kstar.mp hv
    have eq := hp.isUniquelyDecodable hn (ys ++ c :: zs) xs (by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hy _ h
      rcases List.mem_cons.mp h with rfl | h
      · exact hc hC
      exact hz _ h) (fun x h => (hx x h).1) (by simpa using he)
    exact (hx c (by rw [← eq]; simp)).2 hC
  · rintro ⟨hw, h⟩
    obtain ⟨xs, rfl, hx⟩ := Language.mem_kstar.mp hw
    refine Language.join_mem_kstar fun x hm => ⟨hx x hm, fun hC => h ?_⟩
    obtain ⟨ys, zs, rfl⟩ := List.mem_iff_append.mp hm
    have hy : ys.flatten ∈ T∗ := Language.join_mem_kstar fun t ht =>
      hx t (List.mem_append_left _ ht)
    have hz : zs.flatten ∈ T∗ := Language.join_mem_kstar fun t ht =>
      hx t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    exact Language.append_mem_mul (Language.append_mem_mul hy hC) hz

private theorem prefix_blocks (hp : IsPrefixFree T) (hc : C ≤ T) :
    IsPrefixFree ((T - C)∗ * C : Language α) := by
  have first {a b u v : List α} (ha : a ∈ T) (hb : b ∈ T) (e : a ++ u = b ++ v) : a = b := by
    rcases List.append_eq_append_iff.mp e with ⟨t, h, _⟩ | ⟨t, h, _⟩
    · exact hp _ ha _ hb ⟨t, h.symm⟩
    · exact (hp _ hb _ ha ⟨t, h.symm⟩).symm
  intro w hw z hz
  obtain ⟨u, hu, c, hC, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨v, hv, d, hD, rfl⟩ := Language.mem_mul.mp hz
  obtain ⟨xs, rfl, hx⟩ := Language.mem_kstar.mp hu
  obtain ⟨ys, rfl, hy⟩ := Language.mem_kstar.mp hv
  clear hu hv hw hz
  induction xs generalizing ys with
  | nil =>
    rintro ⟨t, he⟩
    cases ys with
    | nil => exact first (hc hC) (hc hD) (v := []) (by simpa using he)
    | cons b bs =>
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at he
      exact ((hy b (by simp)).2 ((first (hc hC) (hy b (by simp)).1 he) ▸ hC)).elim
  | cons a as ih =>
    rintro ⟨t, he⟩
    have ha := hx a (by simp)
    cases ys with
    | nil =>
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.append_assoc] at he
      exact (ha.2 ((first ha.1 (hc hD) (v := []) (by simpa using he)) ▸ hD)).elim
    | cons b bs =>
      simp only [List.flatten_cons, List.append_assoc] at he ⊢
      obtain rfl := first ha.1 (hy b (by simp)).1 he
      exact congrArg (a ++ ·) (ih (fun x h => hx x (List.mem_cons_of_mem _ h)) bs
        (fun x h => hy x (List.mem_cons_of_mem _ h)) ⟨t, by
          simpa only [List.append_assoc] using List.append_cancel_left he⟩)

/-! ## Transitions on a set of monoid elements -/

variable {M : Type} [Monoid M] {f : FreeMonoid α →* M} {Q R : Set M}

private def value (f : FreeMonoid α →* M) (w : List α) : M := f (FreeMonoid.ofList w)

private theorem value_append (u v : List α) :
    value f (u ++ v) = value f u * value f v := by
  simp only [value, FreeMonoid.ofList_append, map_mul]

private def Moves (f : FreeMonoid α →* M) (Q R : Set M) (T : Language α) : Prop :=
  ∀ x ∈ Q, ∀ w ∈ T, x * value f w ∈ R

private def fibre (f : FreeMonoid α →* M) (T : Language α) (x y : M) : Language α :=
  {w | w ∈ T ∧ x * value f w = y}

private def Fibres (f : FreeMonoid α →* M) (Q : Set M) (T : Language α) : Prop :=
  ∀ x ∈ Q, ∀ y, IsStarFree (fibre f T x y)

private theorem Moves.star (h : Moves f Q Q T) : Moves f Q Q T∗ := by
  intro x hx w hw
  obtain ⟨xs, rfl, hs⟩ := Language.mem_kstar.mp hw
  clear hw
  induction xs generalizing x with
  | nil =>
    change x * f 1 ∈ Q
    simpa using hx
  | cons u us ih =>
    rw [List.flatten_cons, value_append, ← mul_assoc]
    exact ih _ (h x hx u (hs u (by simp))) fun v hv => hs v (List.mem_cons_of_mem _ hv)

private theorem Fibres.concat [Finite M] (hB : Fibres f Q B) (hC : Fibres f R C)
    (h : Moves f Q R B) : Fibres f Q (B * C) := by
  intro x hx y
  let L := fun z => fibre f B x z * fibre f C z y
  have eq : fibre f (B * C) x y = {w | ∃ z ∈ R, w ∈ L z} := by
    ext w
    constructor
    · rintro ⟨hw, e⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
      rw [value_append, ← mul_assoc] at e
      exact ⟨_, h x hx u hu, Language.append_mem_mul (a := u) (b := v) ⟨hu, rfl⟩ ⟨hv, e⟩⟩
    · rintro ⟨z, _, hw⟩
      obtain ⟨u, ⟨hu, rfl⟩, v, ⟨hv, e⟩, rfl⟩ := Language.mem_mul.mp hw
      exact ⟨Language.append_mem_mul hu hv, by rw [value_append, ← mul_assoc, e]⟩
  rw [eq]
  exact sf_union R L fun z hz => (hB x hx z).concat (hC z hz y)

private theorem Fibres.union (hB : Fibres f Q B) (hC : Fibres f Q C) : Fibres f Q (B + C) := by
  intro x hx y
  rw [show fibre f (B + C) x y = fibre f B x y + fibre f C x y by
    ext w
    exact or_and_right]
  exact (hB x hx y).union (hC x hx y)

private theorem Fibres.diff (h : Fibres f Q T) (hc : IsStarFree C) : Fibres f Q (T - C) := by
  intro x hx y
  rw [show fibre f (T - C) x y = fibre f T x y - C by
    ext w
    exact and_right_comm]
  exact sf_diff (h x hx y) hc

/-- Mark precisely the codewords with the same action on `Q` as `t`. -/
private def marked (f : FreeMonoid α →* M) (Q : Set M) (T : Language α) (t : List α) :
    Language α := {w | w ∈ T ∧ ∀ x ∈ Q, x * value f w = x * value f t}

private theorem sf_marked [Finite M] (h : Fibres f Q T) (hs : IsStarFree T) (t : List α) :
    IsStarFree (marked f Q T t) := by
  let bad := fun x => T - fibre f T x (x * value f t)
  let U : Language α := {w | ∃ x ∈ Q, w ∈ bad x}
  have eq : marked f Q T t = T - U := by
    ext w
    constructor
    · rintro ⟨hw, he⟩
      exact ⟨hw, fun ⟨x, hx, _, hn⟩ => hn ⟨hw, he x hx⟩⟩
    · rintro ⟨hw, hn⟩
      refine ⟨hw, fun x hx => ?_⟩
      by_contra he
      exact hn ⟨x, hx, hw, fun h => he h.2⟩
  rw [eq]
  exact sf_diff hs (sf_union Q bad fun x hx => sf_diff hs (h x hx _))

private theorem image_strict (ha : IsAperiodic M) {a x : M} (hx : x ∈ Q) (hne : x * a ≠ x)
    (hs : ∀ y ∈ Q, y * a ∈ Q) : (· * a) '' Q ⊂ Q := by
  refine ⟨Set.image_subset_iff.mpr fun y hy => hs y hy, fun h => hne ?_⟩
  have onto (n : ℕ) : ∀ z ∈ Q, ∃ y ∈ Q, y * a ^ n = z := by
    induction n with
    | zero => exact fun z hz => ⟨z, hz, by simp⟩
    | succ n ih =>
      intro z hz
      obtain ⟨u, hu, rfl⟩ := h hz
      obtain ⟨y, hy, rfl⟩ := ih u hu
      exact ⟨y, hy, by rw [pow_succ, ← mul_assoc]⟩
  obtain ⟨n, he⟩ := ha a
  obtain ⟨y, _, rfl⟩ := onto n x hx
  rw [mul_assoc, ← pow_succ, he]

private theorem fixed_fibres (hs : IsStarFree T∗)
    (h : ∀ x ∈ Q, ∀ t ∈ T, x * value f t = x) : Fibres f Q T∗ := by
  intro x hx y
  have fix (w : List α) (hw : w ∈ T∗) : x * value f w = x := by
    have hm : Moves f {x} {x} T := by
      intro z hz t ht
      rw [Set.mem_singleton_iff.mp hz]
      exact h x hx t ht
    exact hm.star x rfl w hw
  by_cases e : x = y
  · rw [show fibre f T∗ x y = T∗ by
      ext w
      exact ⟨fun h => h.1, fun hw => ⟨hw, (fix w hw).trans e⟩⟩]
    exact hs
  · rw [show fibre f T∗ x y = 0 by
      ext w
      exact ⟨fun h => (e ((fix w h.1).symm.trans h.2)).elim,
        fun h => (Language.notMem_zero _ h).elim⟩]
    exact .empty

/-- The transition languages of a code remain star-free under iteration provided its
whole iteration is star-free. Induct on the number of states, then on the number of
monoid elements represented by single codewords. -/
private theorem star_fibres [Finite α] [Finite M] (ha : IsAperiodic M)
    (Q : Set M) (T : Language α) (hp : IsPrefixFree T) (hn : [] ∉ T)
    (hs : IsStarFree T) (hstar : IsStarFree T∗) (hm : Moves f Q Q T)
    (hf : Fibres f Q T) : Fibres f Q T∗ := by
  classical
  by_cases fix : ∀ x ∈ Q, ∀ t ∈ T, x * value f t = x
  · exact fixed_fibres hstar fix
  push Not at fix
  obtain ⟨x, hx, t, ht, hne⟩ := fix
  let C := marked f Q T t
  let B := T - C
  let E := B∗ * C
  let R := (· * value f t) '' Q
  have hc : C ≤ T := fun _ hw => hw.1
  have hb : B ≤ T := fun _ hw => hw.1
  have split : T = B + C := by
    ext w
    change w ∈ T ↔ (w ∈ T ∧ w ∉ C) ∨ w ∈ C
    exact ⟨fun h => (em (w ∈ C)).elim Or.inr (fun n => Or.inl ⟨h, n⟩),
      fun h => h.elim And.left fun hw => hc hw⟩
  have sc : IsStarFree C := sf_marked hf hs t
  have sb : IsStarFree B := sf_diff hs sc
  have sbStar : IsStarFree B∗ := by
    rw [show B = T - C from rfl, star_delete hp hn hc]
    exact sf_diff hstar ((hstar.concat sc).concat hstar)
  have mb : Moves f Q Q B := fun y hy w hw => hm y hy w (hb hw)
  -- No remaining codeword can even have the same value as `t`.
  have smaller : value f '' B ⊂ value f '' T := by
    refine ⟨Set.image_mono hb, fun h => ?_⟩
    obtain ⟨w, hw, he⟩ := h ⟨t, ht, rfl⟩
    exact hw.2 ⟨hw.1, fun y _ => congrArg (y * ·) he⟩
  have fb := star_fibres ha Q B (hp.anti hb) (fun h => hn (hb h)) sb sbStar mb (hf.diff sc)
  have fc : Fibres f Q C := by
    rw [show C = T - B by
      ext w
      change w ∈ C ↔ w ∈ T ∧ ¬(w ∈ T ∧ w ∉ C)
      exact ⟨fun h => ⟨hc h, fun e => e.2 h⟩, fun h => by_contra fun n => h.2 ⟨h.1, n⟩⟩]
    exact hf.diff sb
  -- A whole block ends with the marked action, so it maps Q into R.
  have smallerQ : R ⊂ Q := image_strict ha hx hne fun y hy => hm y hy t ht
  have me : Moves f Q R E := by
    intro y hy w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    rw [value_append, ← mul_assoc]
    have hz := mb.star y hy u hu
    exact ⟨_, hz, (hv.2 _ hz).symm⟩
  have fe : Fibres f Q E := fb.concat fc mb.star
  have seStar : IsStarFree E∗ := by
    rw [show E = B∗ * C from rfl, star_blocks split]
    exact sf_one.union (hstar.concat sc)
  have ne : [] ∉ E := by
    intro h
    obtain ⟨u, _, v, hv, e⟩ := Language.mem_mul.mp h
    exact hn ((List.append_eq_nil_iff.mp e).2 ▸ hc hv)
  have mr : Moves f R R E := fun y hy => me y (smallerQ.1 hy)
  have fr : Fibres f R E := fun y hy => fe y (smallerQ.1 hy)
  have frStar := star_fibres ha R E (prefix_blocks hp hc) ne (sbStar.concat sc) seStar mr fr
  -- Split off the first block before using the smaller state set.
  have tail : Fibres f R B∗ := fun y hy => fb y (smallerQ.1 hy)
  rw [star_split split, ← one_add_mul_kstar (a := E), add_mul, one_mul, mul_assoc]
  exact fb.union (fe.concat (frStar.concat tail mr.star) me)
termination_by (Q.ncard, (value f '' T).ncard)
decreasing_by
  · exact Prod.Lex.right _ (Set.ncard_lt_ncard smaller)
  · exact Prod.Lex.left _ _ (Set.ncard_lt_ncard smallerQ)

private theorem recognized [Finite α] [Finite M] (ha : IsAperiodic M) {L : Language α}
    {A : Set M} (h : Recognizes L f A) : IsStarFree L := by
  have hp : IsPrefixFree (letters α) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    exact e.eq_of_length rfl
  have hn : [] ∉ letters α := by rintro ⟨a, ha⟩; cases ha
  have hf : Fibres f Set.univ (letters α) := by
    intro x _ y
    let S := {a : α | x * value f [a] = y}
    rw [show fibre f (letters α) x y = {w | ∃ a ∈ S, w ∈ ({[a]} : Language α)} by
      ext w
      constructor
      · rintro ⟨⟨a, rfl⟩, e⟩
        exact ⟨a, e, rfl⟩
      · rintro ⟨a, e, hw⟩
        rw [(Language.mem_singleton _ _).mp hw]
        exact ⟨⟨a, rfl⟩, e⟩]
    exact sf_union S (fun a => {[a]}) fun a _ => .singleton a
  have hs : IsStarFree (letters α)∗ := letters_star.symm ▸ IsStarFree.empty.compl
  have all := star_fibres ha Set.univ (letters α) hp hn sf_letters hs
    (fun _ _ _ _ => Set.mem_univ _) hf
  have eq : L = {w | ∃ y ∈ A, w ∈ fibre f (letters α)∗ 1 y} := by
    ext w
    rw [← FreeMonoid.toList_ofList w, h]
    change value f w ∈ A ↔ ∃ y ∈ A, w ∈ (letters α)∗ ∧ 1 * value f w = y
    rw [letters_star, one_mul]
    exact ⟨fun hw => ⟨_, hw, Language.notMem_zero _, rfl⟩, fun ⟨_, hy, _, e⟩ => e.symm ▸ hy⟩
  rw [eq]
  exact sf_union A (fibre f (letters α)∗ 1) fun y _ => all 1 (Set.mem_univ _) y

/-- **Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies
star-free.** Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194. -/
public theorem schutzenberger_converse {Symbol : Type} [Finite Symbol]
    {L : Language Symbol} (hL : L.IsRegular) (h : IsAperiodic (SyntacticMonoid L)) :
    IsStarFree L := by
  let _ := finite_syntacticMonoid_of_isRegular hL
  exact recognized h (recognizes_syntacticMorphism L)

end Cslib.Language.SchutzenbergerConverseWanted
