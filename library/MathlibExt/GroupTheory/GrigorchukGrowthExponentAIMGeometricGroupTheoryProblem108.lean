/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Growth exponent of the first Grigorchuk group

The double logarithm of the ball cardinality, divided by the logarithm of the radius,
converges to `log 2 / log r`, where `r` is the positive root of `X³ - X² - 2X - 4`.

For the upper bound, a weighted length contracts on passing to the two sections, which
gives short encodings of all actions in a ball. For the lower bound, a syllable substitution
repeats a localized action below every vertex of a level. Commutators with these repeated
actions realize independent binary choices at selected vertices. Selecting `2 ^ j` descendants
per block of `j + 3` levels gives the limiting exponent as `j` increases.


## Attribution
Source: AimPL: Amenability of discrete groups, Problem 3.6, http://aimpl.org/amenablediscrete/3/.
UnsolvedMath record UM-20001599 (`AIM-GEOMETRIC_GROUP_THEORY-0108`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108Wanted

open Filter Topology

/-- The generator `a` of the first Grigorchuk group, acting on the vertices of the binary rooted
tree (finite words over `Bool`): it flips the first letter. -/
def grigA : List Bool → List Bool
  | [] => []
  | x :: w => (!x) :: w

mutual
/-- The generator `b = (a, c)`: it fixes the first letter and acts as `a` after `false` and as `c`
after `true`. -/
def grigB : List Bool → List Bool
  | [] => []
  | false :: w => false :: grigA w
  | true :: w => true :: grigC w

/-- The generator `c = (a, d)`. -/
def grigC : List Bool → List Bool
  | [] => []
  | false :: w => false :: grigA w
  | true :: w => true :: grigD w

/-- The generator `d = (1, b)`. -/
def grigD : List Bool → List Bool
  | [] => []
  | false :: w => false :: w
  | true :: w => true :: grigB w
end

/-- The standard generating set `{a, b, c, d}` of the first Grigorchuk group, all involutions. -/
def grigGen : Fin 4 → List Bool → List Bool
  | 0 => grigA
  | 1 => grigB
  | 2 => grigC
  | 3 => grigD

/-- The ball of radius `n` of the first Grigorchuk group in the word metric of `{a, b, c, d}`: the
tree maps that are composites of at most `n` generators (the action on finite words is faithful,
so distinct maps are distinct group elements). -/
def grigBall (n : ℕ) : Set (List Bool → List Bool) :=
  {f | ∃ w : List (Fin 4), w.length ≤ n ∧ f = (w.map grigGen).foldr (· ∘ ·) id}

/-- AimPL Problem 3.6 (Amenability of discrete groups) with the Erschler-Zheng answer: the limit of
`log log |B(n)| / log n` exists for the first Grigorchuk group and equals `log 2 / log r₀`, where
`r₀` is the positive root of `X³ - X² - 2X - 4`. -/
def grigorchukGrowthExponent : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → r₀ ^ 3 - r₀ ^ 2 - 2 * r₀ - 4 = 0 →
    Tendsto (fun n : ℕ => Real.log (Real.log ((grigBall n).ncard)) / Real.log n) atTop
      (𝓝 (Real.log 2 / Real.log r₀))

/-- Each word ball is the image of a finite set of words of bounded length. -/
private theorem grigBall_finite (n : ℕ) : (grigBall n).Finite := by
  let eval (w : List (Fin 4)) := (w.map grigGen).foldr (· ∘ ·) id
  exact ((List.finite_length_le (Fin 4) n).image eval).subset
    fun _ ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩

private theorem grigA_sq (w : List Bool) : grigA (grigA w) = w := by
  cases w <;> simp [grigA]

private theorem stabilizer_products (w : List Bool) :
    grigB (grigB w) = w ∧ grigC (grigC w) = w ∧ grigD (grigD w) = w ∧
    grigB (grigC w) = grigD w ∧ grigC (grigD w) = grigB w ∧ grigD (grigB w) = grigC w ∧
    grigC (grigB w) = grigD w ∧ grigD (grigC w) = grigB w ∧ grigB (grigD w) = grigC w := by
  induction w with
  | nil => simp [grigB, grigC, grigD]
  | cons x w ih =>
    rcases ih with ⟨hbb, hcc, hdd, hbc, hcd, hdb, hcb, hdc, hbd⟩
    cases x <;> simp [grigB, grigC, grigD, grigA_sq, *]

/-- Each generator is its own inverse on finite binary words. -/
private theorem grigGen_involutive (i : Fin 4) : Function.Involutive (grigGen i) := by
  intro w
  obtain ⟨hbb, hcc, hdd, _⟩ := stabilizer_products w
  fin_cases i <;> first | exact grigA_sq w | exact hbb | exact hcc | exact hdd

private abbrev Word := List (Fin 4)

private def action (w : Word) := (w.map grigGen).foldr (· ∘ ·) id

private abbrev fourth (i j : Fin 4) : Fin 4 := ⟨(6 - i.val - j.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem fourth_ne_zero (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    fourth i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem mul_distinct (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (w : List Bool) : grigGen i (grigGen j w) = grigGen (fourth i j) w := by
  obtain ⟨_, _, _, hbc, hcd, hdb, hcb, hdc, hbd⟩ := stabilizer_products w
  fin_cases i <;> fin_cases j <;> first | contradiction | assumption

private def prepend (i : Fin 4) : Word → Word
  | [] => [i]
  | j :: w =>
    if i = j then w else if i ≠ 0 ∧ j ≠ 0 then fourth i j :: w else i :: j :: w

private lemma action_prepend (i : Fin 4) (w : Word) :
    action (prepend i w) = grigGen i ∘ action w := by
  cases w with
  | nil => rfl
  | cons j w =>
    funext v
    by_cases hij : i = j
    · subst j
      simpa [prepend, action] using (grigGen_involutive i (action w v)).symm
    · by_cases h : i ≠ 0 ∧ j ≠ 0
      · simpa [prepend, hij, h, action] using
          (mul_distinct i j h.1 h.2 hij (action w v)).symm
      · simp [prepend, hij, h, action]

private def alternating : Word → Prop
  | i :: j :: w => (i = 0 ↔ j ≠ 0) ∧ alternating (j :: w)
  | _ => True

private lemma alternating_tail (i : Fin 4) (w : Word) (h : alternating (i :: w)) :
    alternating w := by
  cases w with
  | nil => trivial
  | cons j w => exact h.2

private lemma alternating_prepend (i : Fin 4) (w : Word) (h : alternating w) :
    alternating (prepend i w) := by
  cases w with
  | nil => trivial
  | cons j w =>
    by_cases hij : i = j
    · simpa [prepend, hij] using alternating_tail j w h
    · by_cases hn : i ≠ 0 ∧ j ≠ 0
      · rw [prepend, ite_eq_right hij, ite_eq_left hn]
        cases w with
        | nil => trivial
        | cons k w =>
          exact ⟨by simpa [fourth_ne_zero i j hn.1 hn.2 hij, hn.2] using h.1, h.2⟩
      · rw [prepend, ite_eq_right hij, ite_eq_right hn]
        exact ⟨by by_cases hi : i = 0 <;> grind, h⟩

private def weight (η : ℝ) : Fin 4 → ℝ
  | 0 => 1 - η ^ 3
  | 1 => η ^ 3
  | 2 => 1 - η ^ 2
  | 3 => 1 - η

private def mass (η : ℝ) (w : Word) : ℝ := (w.map (weight η)).sum

private structure WeightParam (η : ℝ) : Prop where
  pos : 0 < η
  lt_one : η < 1
  cubic : η ^ 3 + η ^ 2 + η = 2

private lemma weight_pos {η : ℝ} (p : WeightParam η) (i : Fin 4) : 0 < weight η i := by
  have h₂ : η ^ 2 < 1 := pow_lt_one₀ p.pos.le p.lt_one (by decide)
  have h₃ : η ^ 3 < 1 := pow_lt_one₀ p.pos.le p.lt_one (by decide)
  have hp := p.pos
  have hl := p.lt_one
  fin_cases i <;> dsimp [weight] <;> positivity

private lemma weight_triangle {η : ℝ} (p : WeightParam η) (i j : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    weight η (fourth i j) ≤ weight η i + weight η j := by
  have hb := weight_pos p 1
  have hc := weight_pos p 2
  have hd := weight_pos p 3
  change 0 < η ^ 3 at hb
  change 0 < 1 - η ^ 2 at hc
  change 0 < 1 - η at hd
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (norm_num [fourth, weight]; linarith [p.cubic])

private lemma mass_prepend {η : ℝ} (p : WeightParam η) (i : Fin 4) (w : Word) :
    mass η (prepend i w) ≤ weight η i + mass η w := by
  cases w with
  | nil => simp [prepend, mass]
  | cons j w =>
    by_cases hij : i = j
    · subst j
      simp [prepend, mass]
      linarith [weight_pos p i]
    · by_cases h : i ≠ 0 ∧ j ≠ 0
      · rw [prepend, ite_eq_right hij, ite_eq_left h]
        simp only [mass, List.map_cons, List.sum_cons]
        linarith only [weight_triangle p i j h.1 h.2 hij]
      · simp [prepend, hij, h, mass]

private def reduceWord (w : Word) : Word := w.foldr prepend []

private lemma reduceWord_spec {η : ℝ} (p : WeightParam η) (w : Word) :
    alternating (reduceWord w) ∧ action (reduceWord w) = action w ∧
      mass η (reduceWord w) ≤ mass η w := by
  induction w with
  | nil => exact ⟨trivial, rfl, le_rfl⟩
  | cons i w ih =>
    change alternating (prepend i (reduceWord w)) ∧
      action (prepend i (reduceWord w)) = grigGen i ∘ action w ∧
      mass η (prepend i (reduceWord w)) ≤ weight η i + mass η w
    exact ⟨alternating_prepend i _ ih.1, by rw [action_prepend, ih.2.1],
      (mass_prepend p i _).trans (add_le_add_right ih.2.2 _)⟩

private def swap (i : Fin 4) (x : Bool) := if i = 0 then !x else x

private def letterSection : Fin 4 → Bool → Word
  | 0, _ => []
  | 1, false | 2, false => [0]
  | 1, true => [2]
  | 2, true => [3]
  | 3, false => []
  | 3, true => [1]

private lemma letter_action (i : Fin 4) (x : Bool) (v : List Bool) :
    grigGen i (x :: v) = swap i x :: action (letterSection i x) v := by
  fin_cases i <;> cases x <;> rfl

private def side : Word → Bool → Bool
  | [], x => x
  | i :: w, x => swap i (side w x)

private def sectionWord : Word → Bool → Word
  | [], _ => []
  | i :: w, x => letterSection i (side w x) ++ sectionWord w x

private lemma side_ne (w : Word) : side w false ≠ side w true := by
  induction w with
  | nil => decide
  | cons i w ih =>
    by_cases h : i = 0 <;> simpa [side, swap, h] using ih

private lemma action_append (u v : Word) : action (u ++ v) = action u ∘ action v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change grigGen i ∘ action (u ++ v) = (grigGen i ∘ action u) ∘ action v
    rw [ih]
    rfl

private lemma action_section (w : Word) (x : Bool) (v : List Bool) :
    action w (x :: v) = side w x :: action (sectionWord w x) v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change grigGen i (action w (x :: v)) = _
    rw [ih, letter_action, sectionWord, action_append]
    rfl

private def charge (η : ℝ) (i : Fin 4) := if i = 0 then 0 else weight η i + weight η 0

private lemma mass_letterSections {η : ℝ} (p : WeightParam η) (i : Fin 4) :
    mass η (letterSection i false) + mass η (letterSection i true) = η * charge η i := by
  have h := p.cubic
  fin_cases i <;> norm_num [letterSection, mass, charge, weight] <;> nlinarith

private lemma mass_sections {η : ℝ} (p : WeightParam η) (w : Word) :
    mass η (sectionWord w false) + mass η (sectionWord w true) =
      η * (w.map (charge η)).sum := by
  induction w with
  | nil => simp [sectionWord, mass]
  | cons i w ih =>
    have h := mass_letterSections p i
    have hs := side_ne w
    have e : mass η (letterSection i (side w false)) + mass η (letterSection i (side w true))
        = η * charge η i := by
      cases e₁ : side w false <;> cases e₂ : side w true <;> simp_all [add_comm]
    simp only [sectionWord, List.map_cons, List.sum_cons, mul_add]
    simp only [mass, List.map_append, List.sum_append] at ih e ⊢
    linarith

private lemma charge_pair (η : ℝ) (i j : Fin 4) (h : i = 0 ↔ j ≠ 0) :
    charge η i + charge η j = weight η i + weight η j := by
  by_cases hi : i = 0
  · simp [charge, hi, h.mp hi, add_comm]
  · have hj : j = 0 := by by_contra h'; exact hi (h.mpr h')
    simp [charge, hi, hj]

private lemma charge_bound {η : ℝ} (p : WeightParam η) :
    ∀ w : Word, alternating w → (w.map (charge η)).sum ≤ mass η w + weight η 0
  | [], _ => by simpa [mass] using (weight_pos p 0).le
  | [i], _ => by
    by_cases hi : i = 0 <;> simp [charge, mass, hi, (weight_pos p 0).le]
  | i :: j :: w, h => by
    have hp := charge_pair η i j h.1
    have ht := charge_bound p w (alternating_tail j w h.2)
    simp only [mass, List.map_cons, List.sum_cons] at ht ⊢
    linarith

private lemma mass_sections_le {η : ℝ} (p : WeightParam η) (w : Word) (hw : alternating w) :
    mass η (sectionWord w false) + mass η (sectionWord w true) ≤
      η * (mass η w + weight η 0) := by
  rw [mass_sections p]
  exact mul_le_mul_of_nonneg_left (charge_bound p w hw) p.pos.le

private theorem weightParam_of_root {r : ℝ} (hr : 0 < r)
    (h : r ^ 3 - r ^ 2 - 2 * r - 4 = 0) : WeightParam (2 / r) := by
  have hr₂ : 2 < r := by
    by_contra! hle
    nlinarith [mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hle)) (by linarith : 0 ≤ r + 1)]
  refine ⟨div_pos (by norm_num) hr, (div_lt_one hr).mpr hr₂, ?_⟩
  field_simp
  nlinarith

private abbrev TreeMap := List Bool → List Bool
private abbrev Token := Option (Fin 4 ⊕ Bool)

private def glue (swapRoot : Bool) (left right : TreeMap) : TreeMap
  | [] => []
  | false :: v => swapRoot :: left v
  | true :: v => (!swapRoot) :: right v

private lemma action_nil (w : Word) : action w [] = [] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change grigGen i (action w []) = []
    rw [ih]
    fin_cases i <;> rfl

private lemma glue_sections (w : Word) :
    glue (side w false) (action (sectionWord w false)) (action (sectionWord w true)) =
      action w := by
  funext v
  cases v with
  | nil => exact (action_nil w).symm
  | cons x v =>
    rw [action_section]
    cases x with
    | false => rfl
    | true =>
      have h := side_ne w
      cases e₁ : side w false <;> cases e₂ : side w true <;> simp_all [glue]

private def readToken : Token → List TreeMap → List TreeMap
  | none, stack => id :: stack
  | some (.inl i), f :: stack => (grigGen i ∘ f) :: stack
  | some (.inr b), right :: left :: stack => glue b left right :: stack
  | _, stack => stack

private def encode : ℕ → Word → List Token
  | 0, w => w.map (fun i => some (.inl i)) ++ [none]
  | k + 1, w =>
    some (.inr (side w false)) ::
      (encode k (reduceWord (sectionWord w true)) ++
        encode k (reduceWord (sectionWord w false)))

private lemma read_leaf (w : Word) (stack : List TreeMap) :
    (encode 0 w).foldr readToken stack = action w :: stack := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change readToken (some (.inl i)) ((encode 0 w).foldr readToken stack) = _
    rw [ih]
    rfl

private lemma read_encode {η : ℝ} (p : WeightParam η) (k : ℕ) (w : Word)
    (stack : List TreeMap) : (encode k w).foldr readToken stack = action w :: stack := by
  induction k generalizing w stack with
  | zero => exact read_leaf w stack
  | succ k ih =>
    simp only [encode, List.foldr_cons, List.foldr_append, ih, readToken,
      (reduceWord_spec p _).2.1, glue_sections]

private lemma weight_le_one {η : ℝ} (p : WeightParam η) (i : Fin 4) : weight η i ≤ 1 := by
  have h₃ := pow_le_one₀ p.pos.le p.lt_one.le (n := 3)
  have hp := p.pos
  fin_cases i <;> dsimp [weight] <;> nlinarith [sq_nonneg η, pow_pos hp 3]

private lemma mass_le_length {η : ℝ} (p : WeightParam η) (w : Word) :
    mass η w ≤ w.length := by
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    simpa [mass, add_comm] using add_le_add (weight_le_one p i) ih

private lemma length_le_mass {η : ℝ} (p : WeightParam η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Word, (w.length : ℝ) ≤ A * mass η w := by
  let A := ∑ i : Fin 4, (weight η i)⁻¹
  have ha : ∀ i : Fin 4, (weight η i)⁻¹ ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (weight_pos p j).le) (Finset.mem_univ i)
  refine ⟨A, (inv_nonneg.mpr (weight_pos p 0).le).trans (ha 0), fun w => ?_⟩
  induction w with
  | nil => simp [mass]
  | cons i w ih =>
    have h := mul_le_mul_of_nonneg_right (ha i) (weight_pos p i).le
    rw [inv_mul_cancel₀ (weight_pos p i).ne'] at h
    change ((w.length + 1 : ℕ) : ℝ) ≤ A * (weight η i + mass η w)
    push_cast
    linarith

private lemma encoding_length_bound {η : ℝ} (p : WeightParam η) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (k : ℕ) (w : Word), alternating w →
      ((encode k w).length : ℝ) ≤ A * η ^ k * mass η w + B * 2 ^ k := by
  obtain ⟨A, ha, hA⟩ := length_le_mass p
  let D := 1 + A * weight η 0
  have hd : 0 ≤ D := by dsimp [D]; have := weight_pos p 0; positivity
  have estimate (k : ℕ) (w : Word) (h : alternating w) :
      ((encode k w).length : ℝ) ≤ A * η ^ k * mass η w + (D + 1) * 2 ^ k - D := by
    induction k generalizing w with
    | zero =>
      simp only [encode, List.length_append, List.length_map, List.length_singleton, Nat.cast_add,
        Nat.cast_one, pow_zero, mul_one]
      linarith [hA w]
    | succ k ih =>
      let l := sectionWord w false
      let r := sectionWord w true
      obtain ⟨hl, _, hm₁⟩ := reduceWord_spec p l
      obtain ⟨hr, _, hm₂⟩ := reduceWord_spec p r
      have hc : mass η (reduceWord l) + mass η (reduceWord r) ≤ η * (mass η w + weight η 0) :=
        (add_le_add hm₁ hm₂).trans (mass_sections_le p w h)
      have he := mul_le_mul_of_nonneg_left hc (mul_nonneg ha (pow_nonneg p.pos.le k))
      have ht : A * η ^ (k + 1) * weight η 0 ≤ A * weight η 0 := by
        have hk := pow_le_one₀ p.pos.le p.lt_one.le (n := k + 1)
        apply mul_le_mul_of_nonneg_right _ (weight_pos p 0).le
        simpa using mul_le_mul_of_nonneg_left hk ha
      change (((encode k (reduceWord r) ++ encode k (reduceWord l)).length + 1 : ℕ) : ℝ) ≤ _
      rw [List.length_append]
      push_cast
      simp only [pow_succ] at ht ⊢
      dsimp [D] at *
      linarith [ih _ hl, ih _ hr]
  exact ⟨A, D + 1, ha, by linarith, fun k w h => (estimate k w h).trans (sub_le_self _ hd)⟩

private lemma ncard_codes (N : ℕ) : {u : List Token | u.length ≤ N}.ncard ≤ 8 ^ N := by
  let pad (u : List Token) (i : Fin N) := u[i.val]?
  have hinj : Set.InjOn pad {u : List Token | u.length ≤ N} := by
    intro u hu v hv he
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · exact congrFun he ⟨i, hi⟩
    · change u.length ≤ N at hu
      change v.length ≤ N at hv
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  calc
    _ ≤ (Set.univ : Set (Fin N → Option Token)).ncard :=
      Set.ncard_le_ncard_of_injOn pad (by simp) hinj
    _ = _ := by simp [Set.ncard_univ, Nat.card_eq_fintype_card, Token]

private def decode (u : List Token) : TreeMap := (u.foldr readToken []).headD id

private lemma ball_bound_of_encoding {η : ℝ} (p : WeightParam η) {n k N : ℕ}
    (h : ∀ w : Word, w.length ≤ n → (encode k (reduceWord w)).length ≤ N) :
    (grigBall n).ncard ≤ 8 ^ N := by
  let short := {u : List Token | u.length ≤ N}
  have hs : short.Finite := List.finite_length_le Token N
  have hsub : grigBall n ⊆ decode '' short := by
    rintro _ ⟨w, hn, rfl⟩
    refine ⟨_, h w hn, ?_⟩
    rw [decode, read_encode p]
    exact (reduceWord_spec p w).2.1
  exact (Set.ncard_le_ncard hsub (hs.image _)).trans
    ((Set.ncard_image_le hs).trans (ncard_codes N))

private lemma ball_pos (n : ℕ) : 0 < (grigBall n).ncard :=
  (Set.ncard_pos (grigBall_finite n)).mpr ⟨id, [], Nat.zero_le _, rfl⟩

/-- The logarithm of the ball cardinality is bounded above by a constant multiple of
the radius raised to the growth exponent. -/
private theorem grigBall_log_upper {r : ℝ} (hr : 0 < r) (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log ((grigBall n).ncard) ≤ C * (n : ℝ) ^ (Real.log 2 / Real.log r) := by
  let η := 2 / r
  have p : WeightParam η := weightParam_of_root hr hc
  have hr₂ := (div_lt_one hr).mp p.lt_one
  have hr₁ : 1 < r := by linarith
  let α := Real.log 2 / Real.log r
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hr₁)
  have hexp : r ^ α = 2 := by
    rw [Real.rpow_def_of_pos hr, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [α]
    field_simp [(Real.log_pos hr₁).ne']
  obtain ⟨A, B, ha, hb, henc⟩ := encoding_length_bound p
  let D := A * r + B
  have hd : 0 ≤ D := add_nonneg (mul_nonneg ha hr.le) hb
  have hlog : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨(D + 1) * Real.log 8, mul_pos (by linarith) hlog, fun n hn => ?_⟩
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near (by exact_mod_cast hn : (1 : ℝ) ≤ n) hr₁
  have hη : η ^ k * (n : ℝ) ≤ r * 2 ^ k := calc
    _ ≤ η ^ k * r ^ (k + 1) := mul_le_mul_of_nonneg_left hk₂.le (pow_nonneg p.pos.le _)
    _ = r * 2 ^ k := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have e : η * r = 2 := div_mul_cancel₀ _ hr.ne'
      rw [e, mul_comm]
  have hpow : (2 : ℝ) ^ k ≤ (n : ℝ) ^ α := calc
    _ = (r ^ k) ^ α := by
      rw [← hexp, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast_mul hr.le, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hr.le _) hk₁ hα.le
  let N := ⌈D * 2 ^ k⌉₊
  have hN : (N : ℝ) ≤ (D + 1) * 2 ^ k := by
    have hpos : 0 ≤ D * 2 ^ k := by positivity
    have ht : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith [Nat.ceil_lt_add_one hpos]
  have hcard : (grigBall n).ncard ≤ 8 ^ N := by
    apply ball_bound_of_encoding p (k := k)
    intro w hw
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_trans _ (Nat.le_ceil (D * 2 ^ k))
    obtain ⟨hAlt, _, hm⟩ := reduceWord_spec p w
    have hm' := hm.trans ((mass_le_length p w).trans (Nat.cast_le.mpr hw))
    have h₁ := mul_le_mul_of_nonneg_left hm' (mul_nonneg ha (pow_nonneg p.pos.le k))
    have h₂ := mul_le_mul_of_nonneg_left hη ha
    dsimp [D]
    linarith [henc k _ hAlt]
  have h := Real.log_le_log (by exact_mod_cast ball_pos n)
    (by exact_mod_cast hcard : ((grigBall n).ncard : ℝ) ≤ (8 : ℝ) ^ N)
  rw [Real.log_pow] at h
  calc
    _ ≤ (N : ℝ) * Real.log 8 := h
    _ ≤ ((D + 1) * 2 ^ k) * Real.log 8 := mul_le_mul_of_nonneg_right hN hlog.le
    _ ≤ _ := by
      change _ ≤ ((D + 1) * Real.log 8) * (n : ℝ) ^ α
      nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith : 0 ≤ D + 1) hlog.le)]

private def evaluate (f : Fin 4 → TreeMap) (w : Word) : TreeMap :=
  (w.map f).foldr (· ∘ ·) id

private lemma evaluate_append (f : Fin 4 → TreeMap) (u v : Word) :
    evaluate f (u ++ v) = evaluate f u ∘ evaluate f v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change f i ∘ evaluate f (u ++ v) = (f i ∘ evaluate f u) ∘ evaluate f v
    rw [ih]
    rfl

private def liftLetter : Fin 4 → Word
  | 0 => [0, 2, 0]
  | 1 => [3]
  | 2 => [1]
  | 3 => [2]

private def liftWord (w : Word) : Word := w.flatMap liftLetter

private lemma evaluate_lift (f : Fin 4 → TreeMap) (w : Word) :
    evaluate f (liftWord w) = evaluate (fun i => evaluate f (liftLetter i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change evaluate f (liftLetter i ++ liftWord w) = _
    rw [evaluate_append, ih]
    rfl

private def shadow : Fin 4 → TreeMap
  | 0 => grigD
  | 1 => id
  | 2 => grigA
  | 3 => grigA

private lemma lift_action (w : Word) (v : List Bool) :
    action (liftWord w) (false :: v) = false :: evaluate shadow w v ∧
    action (liftWord w) (true :: v) = true :: action w v := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons i w ih =>
    change action (liftLetter i ++ liftWord w) _ = _ ∧ action (liftLetter i ++ liftWord w) _ = _
    rw [action_append]
    simp only [Function.comp_apply, ih.1, ih.2]
    fin_cases i <;> exact ⟨rfl, rfl⟩

private def toggle (b : Bool) : TreeMap := if b then grigB else id

private def blockAction (b : Bool) (m : Bool → Bool) : TreeMap
  | [] => []
  | x :: v => (b ^^ x) :: toggle (m x) v

private def IsBlock (f : TreeMap) := ∃ b m, f = blockAction b m

private lemma block_id : IsBlock id := by
  refine ⟨false, fun _ => false, funext fun v => ?_⟩
  cases v <;> simp [blockAction, toggle]

private lemma toggle_comp (b c : Bool) (v : List Bool) :
    toggle b (toggle c v) = toggle (b ^^ c) v := by
  cases b <;> cases c <;> simp [toggle, (stabilizer_products v).1]

private lemma block_comp {f g : TreeMap} (hf : IsBlock f) (hg : IsBlock g) :
    IsBlock (f ∘ g) := by
  obtain ⟨b, m, rfl⟩ := hf
  obtain ⟨c, n, rfl⟩ := hg
  refine ⟨b ^^ c, fun x => m (c ^^ x) ^^ n x, funext fun v => ?_⟩
  cases v with
  | nil => rfl
  | cons x v => simp [blockAction, toggle_comp]

private lemma block_fourth {f : TreeMap} (hf : IsBlock f) (v : List Bool) :
    f (f (f (f v))) = v := by
  obtain ⟨b, m, rfl⟩ := hf
  cases v with
  | nil => rfl
  | cons x v =>
    cases b <;> cases x <;> cases hl : m false <;> cases hr : m true <;>
      simp [blockAction, toggle, *, (stabilizer_products _).1]

private lemma evaluate_block (f : Fin 4 → TreeMap) (hf : ∀ i, IsBlock (f i)) (w : Word) :
    IsBlock (evaluate f w) := by
  induction w with
  | nil => exact block_id
  | cons i w ih => exact block_comp (f := f i) (g := evaluate f w) (hf i) ih

private lemma shadow_block (i : Fin 4) : IsBlock (shadow i) := by
  have hA : IsBlock grigA := by
    refine ⟨true, fun _ => false, funext fun v => ?_⟩
    cases v <;> simp [blockAction, toggle, grigA]
  have hD : IsBlock grigD := by
    refine ⟨false, id, funext fun v => ?_⟩
    cases v with
    | nil => rfl
    | cons x v => cases x <;> rfl
  fin_cases i <;> first | exact hD | exact block_id | exact hA

private def law (w : Word) : Prop :=
  ∀ f : Fin 4 → TreeMap, (∀ i, Function.Involutive (f i)) → (∀ i, IsBlock (f i)) →
    evaluate f w = id

private lemma shadow_law {w : Word} (h : law w) : evaluate shadow w = id := by
  apply h _ _ shadow_block
  intro i
  fin_cases i <;>
    first | exact grigGen_involutive 3 | exact grigGen_involutive 0 | exact fun _ => rfl

private lemma law_lift {w : Word} (hw : law w) : law (liftWord w) := by
  intro f hfinv hf
  rw [evaluate_lift]
  apply hw _ _ (fun i => evaluate_block f hf _)
  intro i v
  fin_cases i
  · change f 0 (f 2 (f 0 (f 0 (f 2 (f 0 v))))) = v
    rw [hfinv 0, hfinv 2, hfinv 0]
  · exact hfinv 3 v
  · exact hfinv 1 v
  · exact hfinv 2 v

private def seed : Word := [0, 1, 0, 1, 0, 1, 0, 1]

private lemma seed_law : law seed := by
  intro f _ hf
  funext v
  exact block_fourth (block_comp (hf 0) (hf 1)) v

private def joinWords (u v : Word) : Word := 0 :: (liftWord u ++ 0 :: liftWord v)

private lemma law_join {u v : Word} (hu : law u) (hv : law v) : law (joinWords u v) := by
  intro f hfinv hf
  funext t
  change f 0 (evaluate f (liftWord u ++ 0 :: liftWord v) t) = t
  rw [evaluate_append]
  change f 0 (evaluate f (liftWord u) (f 0 (evaluate f (liftWord v) t))) = t
  rw [law_lift hu f hfinv hf, law_lift hv f hfinv hf]
  exact hfinv 0 t

private lemma action_join {u v : Word} (hu : law u) (hv : law v) (t : List Bool) :
    action (joinWords u v) (false :: t) = false :: action u t ∧
    action (joinWords u v) (true :: t) = true :: action v t := by
  have act (x : Bool) :
      action (joinWords u v) (x :: t) =
        grigA (action (liftWord u) (grigA (action (liftWord v) (x :: t)))) := by
    change grigA (action (liftWord u ++ 0 :: liftWord v) _) = _
    rw [action_append]
    rfl
  constructor
  · rw [act, (lift_action v t).1, shadow_law hv]
    change grigA (action (liftWord u) (true :: t)) = _
    rw [(lift_action u t).2]
    rfl
  · rw [act, (lift_action v t).2]
    change grigA (action (liftWord u) (false :: action v t)) = _
    rw [(lift_action u _).1, shadow_law hu]
    rfl

-- The syllables numbered 0, 1 and 2 are ab, ac and ad.
private abbrev Syllables := List (Fin 3)

private def spell (u : Syllables) : Word := u.flatMap fun i => [0, i.succ]

private def expandSyllable : Fin 3 → Syllables
  | 0 => [1, 2, 0]
  | 1 => [0, 0]
  | 2 => [1, 1]

private def expand (u : Syllables) : Syllables := u.flatMap expandSyllable

private def orient (x : Bool) : TreeMap := if x then id else grigA

private def turn (u : Syllables) (x : Bool) : Bool :=
  u.foldr (fun i y => if i = 0 then !y else y) x

private lemma turn_append (u v : Syllables) (x : Bool) :
    turn (u ++ v) x = turn u (turn v x) := by simp [turn]

private lemma turn_expand (u : Syllables) (x : Bool) : turn (expand u) x = turn u x := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change turn (expandSyllable i ++ expand u) x = _
    rw [turn_append, ih]
    fin_cases i <;> simp [expandSyllable, turn]

private lemma expand_one_action (i : Fin 3) (x : Bool) (v : List Bool) :
    action (spell (expandSyllable i)) (x :: orient x v) =
      turn [i] x :: orient (turn [i] x) (action (spell [i]) v) := by
  have hdc : grigD (grigC v) = grigB v := (stabilizer_products v).2.2.2.2.2.2.2.1
  fin_cases i <;> cases x
  · change true :: grigA (grigB (grigA (grigA v))) = true :: grigA (grigB v)
    rw [grigA_sq]
  · change false :: grigD (grigC v) = false :: grigA (grigA (grigB v))
    rw [hdc, grigA_sq]
  · change false :: grigC (grigA (grigA v)) = false :: grigA (grigA (grigC v))
    simp only [grigA_sq]
  · rfl
  · change false :: grigD (grigA (grigA v)) = false :: grigA (grigA (grigD v))
    simp only [grigA_sq]
  · rfl

private lemma expand_action (u : Syllables) (x : Bool) (v : List Bool) :
    action (spell (expand u)) (x :: orient x v) =
      turn u x :: orient (turn u x) (action (spell u) v) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change action (spell (expandSyllable i ++ expand u)) _ = _
    rw [show spell (expandSyllable i ++ expand u) =
        spell (expandSyllable i) ++ spell (expand u) by simp [spell], action_append]
    simp only [Function.comp_apply, ih, expand_one_action]
    rfl

private def scaleWeight (r : ℝ) : Fin 3 → ℝ
  | 0 => r ^ 2
  | 1 => 2 * r
  | 2 => 4

private def scaleMass (r : ℝ) (u : Syllables) : ℝ := (u.map (scaleWeight r)).sum

private lemma expand_scaleMass {r : ℝ} (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0)
    (u : Syllables) : scaleMass r (expand u) = r * scaleMass r u := by
  have h (i : Fin 3) : scaleMass r (expandSyllable i) = r * scaleWeight r i := by
    fin_cases i <;> simp [expandSyllable, scaleMass, scaleWeight] <;> nlinarith
  induction u with
  | nil => simp [expand, scaleMass]
  | cons i u ih =>
    change scaleMass r (expandSyllable i ++ expand u) = _
    simpa [scaleMass, mul_add] using congrArg₂ (· + ·) (h i) ih

private lemma spell_length_le {r : ℝ} (hr : 2 < r) (u : Syllables) :
    2 * ((spell u).length : ℝ) ≤ scaleMass r u := by
  have h (i : Fin 3) : 4 ≤ scaleWeight r i := by
    fin_cases i <;> dsimp [scaleWeight] <;> nlinarith [sq_nonneg (r - 2)]
  induction u with
  | nil => simp [spell, scaleMass]
  | cons i u ih =>
    change 2 * (((0 :: i.succ :: spell u).length : ℕ) : ℝ) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, scaleMass, List.map_cons,
      List.sum_cons] at ih ⊢
    linarith [h i]

private lemma spell_append (u v : Syllables) : spell (u ++ v) = spell u ++ spell v := by
  simp [spell]

private lemma reverse_action (w : Word) (v : List Bool) :
    action w.reverse (action w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, action_append]
    change action w.reverse (grigGen i (grigGen i (action w v))) = v
    rw [grigGen_involutive i, ih]


private lemma reverse_fixes (w : Word) (v : List Bool) (h : action w v = v) :
    action w.reverse v = v := by simpa only [h] using reverse_action w v

private def syllableA : Syllables := [1, 2, 2, 2, 0]

private lemma syllableA_action (v : List Bool) : action (spell syllableA) v = grigA v := by
  have had (t : List Bool) :
      grigA (grigD (grigA (grigD (grigA (grigD t))))) = grigD (grigA t) := by
    cases t with
    | nil => rfl
    | cons x t =>
      cases x
      · rfl
      · exact congrArg (false :: ·) (stabilizer_products t).1
  change grigA (grigC (grigA (grigD (grigA (grigD (grigA (grigD (grigA (grigB v))))))))) = _
  rw [had, grigA_sq, (stabilizer_products v).2.2.2.2.2.1,
    (stabilizer_products v).2.1]

private def toSyllables : Fin 4 → Syllables
  | 0 => syllableA
  | 1 => syllableA ++ [0]
  | 2 => syllableA ++ [1]
  | 3 => syllableA ++ [2]

private lemma toSyllables_action (i : Fin 4) (v : List Bool) :
    action (spell (toSyllables i)) v = grigGen i v := by
  fin_cases i
  · exact syllableA_action v
  all_goals
    first
    | change action (spell (syllableA ++ [0])) v = grigB v
    | change action (spell (syllableA ++ [1])) v = grigC v
    | change action (spell (syllableA ++ [2])) v = grigD v
    rw [spell_append, action_append, Function.comp_apply, syllableA_action]
    exact grigA_sq _

private def transcribe (w : Word) : Syllables := w.flatMap toSyllables

private lemma transcribe_action (w : Word) (v : List Bool) :
    action (spell (transcribe w)) v = action w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change action (spell (toSyllables i ++ transcribe w)) v = _
    rw [spell_append, action_append, Function.comp_apply, ih, toSyllables_action]
    rfl

private lemma turn_twice (u : Syllables) (x : Bool) : turn u (turn u x) = x := by
  have h : ∀ y, turn u (!y) = !turn u y := by
    induction u with
    | nil => simp [turn]
    | cons i u ih =>
      intro y
      change (if i = 0 then !turn u (!y) else turn u (!y)) = _
      rw [ih]
      by_cases hi : i = 0 <;> simp [turn, hi]
  have h' := h false
  cases e : turn u false <;> cases x <;> simp_all

private def expandIter : ℕ → Syllables → Syllables
  | 0, u => u
  | k + 1, u => expand (expandIter k u)

private lemma expandIter_mass {r : ℝ} (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0)
    (k : ℕ) (u : Syllables) : scaleMass r (expandIter k u) = r ^ k * scaleMass r u := by
  induction k with
  | zero => simp [expandIter]
  | succ k ih => rw [expandIter, expand_scaleMass hc, ih, pow_succ]; ring

-- A doubled word has trivial root permutation after expansion. When its action commutes
-- with the root flip, the changes of orientation in both sections cancel.
private lemma expandIter_diagonal (u : Syllables) (hu : ∀ x, turn u x = x)
    (ha : ∀ v, action (spell u) (grigA v) = grigA (action (spell u) v)) (m : ℕ) :
    ∀ (p v : List Bool), p.length = m →
      action (spell (expandIter m u)) (p ++ v) = p ++ action (spell u) v := by
  suffices (∀ x, turn (expandIter m u) x = x) ∧
      (∀ v, action (spell (expandIter m u)) (grigA v) =
        grigA (action (spell (expandIter m u)) v)) ∧
      ∀ (p v : List Bool), p.length = m →
        action (spell (expandIter m u)) (p ++ v) = p ++ action (spell u) v from this.2.2
  induction m with
  | zero =>
    refine ⟨hu, ha, fun p v hp => ?_⟩
    have he : p = [] := List.length_eq_zero_iff.mp hp
    simp [he, expandIter]
  | succ m ih =>
    obtain ⟨ht, hcomm, hp⟩ := ih
    have h (x : Bool) (v : List Bool) :
        action (spell (expandIter (m + 1) u)) (x :: v) =
          x :: action (spell (expandIter m u)) v := by
      cases x
      · simpa only [ht, orient, Bool.false_eq_true, ↓reduceIte, hcomm, grigA_sq, expandIter] using
          expand_action (expandIter m u) false (grigA v)
      · simpa only [ht, orient, ↓reduceIte, id_eq, expandIter] using
          expand_action (expandIter m u) true v
    refine ⟨fun x => (turn_expand _ x).trans (ht x), ?_, ?_⟩
    · intro v
      cases v with
      | nil => simp only [grigA, action_nil]
      | cons x v => simp only [grigA, h]
    · intro p v hlen
      cases p with
      | nil => simp at hlen
      | cons x p => simp only [List.cons_append, h, hp p v (Nat.succ.inj hlen)]

private def rigidWord : List Bool → Word
  | [] => seed
  | false :: u => joinWords (rigidWord u) []
  | true :: u => joinWords [] (rigidWord u)

private lemma rigid_law (u : List Bool) : law (rigidWord u) := by
  have h : law [] := fun _ _ _ => rfl
  induction u with
  | nil => exact seed_law
  | cons x u ih => cases x <;> first | exact law_join ih h | exact law_join h ih

private lemma rigid_action (u z v : List Bool) (h : z.length = u.length) :
    action (rigidWord u) (z ++ v) = z ++ (if z = u then action seed v else v) := by
  induction u generalizing z with
  | nil =>
    have he : z = [] := List.length_eq_zero_iff.mp h
    simp [he, rigidWord]
  | cons x u ih =>
    cases z with
    | nil => simp at h
    | cons y z =>
      have h' := ih z (Nat.succ.inj h)
      have he : law [] := fun _ _ _ => rfl
      cases x <;> cases y
      · simpa [rigidWord, h'] using (action_join (rigid_law u) he (z ++ v)).1
      · simpa [rigidWord, action] using (action_join (rigid_law u) he (z ++ v)).2
      · simpa [rigidWord, action] using (action_join he (rigid_law u) (z ++ v)).1
      · simpa [rigidWord, h'] using (action_join he (rigid_law u) (z ++ v)).2

private abbrev Chunk (j : ℕ) := Fin j → Bool

private def suffix {j : ℕ} (z : Chunk j) : List Bool := false :: false :: List.ofFn z

private def port {j : ℕ} (z : Chunk j) : List Bool := false :: suffix z

private lemma port_length {j : ℕ} (z : Chunk j) : (port z).length = j + 3 := by
  simp [port, suffix, Nat.add_assoc]

-- Place the same rigid action in both halves so that the resulting action commutes with a.
private def maskHalf {j : ℕ} (z : Chunk j) : Word := 0 :: liftWord (rigidWord (suffix z))

private def mask {j : ℕ} (z : Chunk j) : Syllables :=
  transcribe (maskHalf z) ++ transcribe (maskHalf z)

private lemma mask_action {j : ℕ} (z : Chunk j) (x : Bool) (v : List Bool) :
    action (spell (mask z)) (x :: v) = x :: action (rigidWord (suffix z)) v := by
  rw [mask, spell_append, action_append, Function.comp_apply, transcribe_action, transcribe_action]
  rw [← Function.comp_apply (f := action (maskHalf z)), ← action_append]
  cases x
  · exact (action_join (rigid_law (suffix z)) (rigid_law (suffix z)) v).1
  · exact (action_join (rigid_law (suffix z)) (rigid_law (suffix z)) v).2


private lemma mask_comm {j : ℕ} (z : Chunk j) (v : List Bool) :
    action (spell (mask z)) (grigA v) = grigA (action (spell (mask z)) v) := by
  cases v with
  | nil => simp only [grigA, action_nil]
  | cons x v => simp only [grigA, mask_action]

private def repeatMask {j : ℕ} (m : ℕ) (z : Chunk j) : Word := spell (expandIter m (mask z))

private lemma repeatMask_at {j m : ℕ} (i : Chunk j) (p v : List Bool) (hp : p.length = m) :
    action (repeatMask m i) (p ++ v) = p ++ action (spell (mask i)) v :=
  expandIter_diagonal _ (fun x => (turn_append _ _ x).trans (turn_twice _ _))
    (mask_comm i) m p v hp

private lemma mask_port {j : ℕ} (i z : Chunk j) (v : List Bool) :
    action (spell (mask i)) (port z ++ v) = port z ++ (if z = i then action seed v else v) := by
  change action _ (false :: (suffix z ++ v)) = _
  rw [mask_action, rigid_action _ _ _ (by simp [suffix])]
  simp [port, suffix]

private lemma seed_moves_port {j : ℕ} (z : Chunk j) (v : List Bool) :
    ∃ t, action seed (port z ++ v) = false :: false :: true :: t := by
  exact ⟨_, rfl⟩

private lemma mask_after_seed {j : ℕ} (i z : Chunk j) (v : List Bool) :
    action (spell (mask i)) (action seed (port z ++ v)) = action seed (port z ++ v) := by
  obtain ⟨t, ht⟩ := seed_moves_port z v
  rw [ht, mask_action]
  change false :: action (rigidWord (false :: false :: List.ofFn i)) (false :: true :: t) = _
  have he : law [] := fun _ _ _ => rfl
  have h₁ := (action_join (rigid_law (false :: List.ofFn i)) he (true :: t)).1
  have h₂ := (action_join (rigid_law (List.ofFn i)) he t).2
  change false :: action (joinWords (rigidWord (false :: List.ofFn i)) []) (false :: true :: t) = _
  rw [h₁]
  change false :: false :: action (joinWords (rigidWord (List.ofFn i)) []) (true :: t) = _
  rw [h₂]
  rfl

private lemma action_reverse_right (w : Word) (v : List Bool) :
    action w (action w.reverse v) = v := by simpa using reverse_action w.reverse v

private lemma repeatMask_reverse {j m : ℕ} (i : Chunk j) (p v : List Bool) (hp : p.length = m) :
    action (repeatMask m i).reverse (p ++ v) = p ++ action (spell (mask i)).reverse v := by
  have h := reverse_action (repeatMask m i) (p ++ action (spell (mask i)).reverse v)
  rwa [repeatMask_at i p _ hp, action_reverse_right] at h

private def signal (b : Bool) (v : List Bool) := if b then action seed v else v

-- The seed moves the entire 000 subtree into the 001 subtree. There the mask fixes every
-- vertex. Its commutator with a word recording a bit therefore reproduces the seed at the
-- selected descendant precisely when the bit is set.
private def selectWord {j : ℕ} (m : ℕ) (i : Chunk j) (w : Word) : Word :=
  let h := repeatMask m i
  h ++ w.reverse ++ h.reverse ++ w

private lemma select_action {j m : ℕ} (i z : Chunk j) (w : Word) (p v : List Bool)
    (hp : p.length = m) (b : Bool) (hw : ∀ t, action w (p ++ t) = p ++ signal b t) :
    action (selectWord m i w) (p ++ (port z ++ v)) =
      p ++ (port z ++ signal (if z = i then b else false) v) := by
  simp only [selectWord, action_append, Function.comp_apply]
  cases b with
  | false =>
    have hw' (t) : action w (p ++ t) = p ++ t := hw t
    rw [hw', repeatMask_reverse i p _ hp, reverse_fixes w _ (hw' _),
      repeatMask_at i p _ hp, action_reverse_right]
    simp [signal]
  | true =>
    have hf : action (repeatMask m i) (action w (p ++ (port z ++ v))) =
        action w (p ++ (port z ++ v)) := by
      rw [hw]
      change action _ (p ++ action seed (port z ++ v)) = _
      rw [repeatMask_at i p _ hp, mask_after_seed]
      rfl
    rw [reverse_fixes _ _ hf, reverse_action, repeatMask_at i p _ hp, mask_port]
    by_cases he : z = i <;> simp [signal, he]

private def Sites (j : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Sites j k × Chunk j

private def siteWord {j : ℕ} : (k : ℕ) → Sites j k → List Bool
  | 0, _ => []
  | k + 1, (p, z) => siteWord k p ++ port z

private lemma site_length {j : ℕ} (k : ℕ) (p : Sites j k) :
    (siteWord k p).length = (j + 3) * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨q, z⟩ := p
    simp [siteWord, ih, port_length, Nat.mul_succ]

private lemma sites_card (j k : ℕ) : Nat.card (Sites j k) = (2 ^ j) ^ k := by
  induction k with
  | zero => simp [Sites]
  | succ k ih =>
    rw [Sites, Nat.card_prod, ih, pow_succ]
    simp [Chunk, Nat.card_eq_fintype_card]

private def records {j k : ℕ} (w : Word) (labels : Sites j k → Bool) :=
  ∀ (p : Sites j k) (v : List Bool), action w (siteWord k p ++ v) =
    siteWord k p ++ signal (labels p) v

private lemma combine_sites {j k : ℕ} {L H : ℝ} (labels : Sites j (k + 1) → Bool)
    (hw : ∀ i : Chunk j, ∃ w : Word, w.length ≤ L ∧ records w (fun p => labels (p, i)))
    (hh : ∀ i : Chunk j, ((repeatMask ((j + 3) * k) i).length : ℝ) ≤ H) :
    ∃ w : Word, w.length ≤ (2 : ℝ) ^ j * (2 * L + 2 * H) ∧ records w labels := by
  classical
  let m := (j + 3) * k
  have build (s : Finset (Chunk j)) : ∃ w : Word,
      w.length ≤ (s.card : ℝ) * (2 * L + 2 * H) ∧
      ∀ (p : Sites j k) (z : Chunk j) (v : List Bool),
        action w (siteWord k p ++ (port z ++ v)) =
          siteWord k p ++ (port z ++ signal (if z ∈ s then labels (p, z) else false) v) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp [action, signal]⟩
    | @insert i s hi ih =>
      obtain ⟨w, hwl, hwa⟩ := hw i
      obtain ⟨u, hul, hua⟩ := ih
      refine ⟨selectWord m i w ++ u, ?_, ?_⟩
      · have hb := hh i
        simp only [selectWord, List.length_append, List.length_reverse, Nat.cast_add,
          Finset.card_insert_of_notMem hi, Nat.cast_one]
        dsimp [m]
        linarith
      · intro p z v
        rw [action_append, Function.comp_apply, hua,
          select_action i z w _ _ (site_length k p) _ (hwa p)]
        by_cases e : z = i
        · subst z
          simp [hi, signal]
        · simp [e, signal]
  obtain ⟨w, hl, h⟩ := build Finset.univ
  refine ⟨w, by simpa [Chunk] using hl, ?_⟩
  rintro ⟨p, z⟩ v
  simpa [siteWord, List.append_assoc] using h p z v

-- At each step the commutators use two old words per descendant. The cost multiplier
-- `2 * 2 ^ j` is smaller than the available radius multiplier `r ^ (j + 3)`.
private lemma efficient_records {r : ℝ} (hr : 0 < r) (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0)
    (j : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (k : ℕ) (labels : Sites j k → Bool),
      ∃ w : Word, w.length ≤ D * (r ^ (j + 3)) ^ k ∧ records w labels := by
  classical
  have hr₂ := (div_lt_one hr).mp (weightParam_of_root hr hc).lt_one
  let C := ∑ i : Chunk j, scaleMass r (mask i)
  have hmask (m : ℕ) (i : Chunk j) : ((repeatMask m i).length : ℝ) ≤ C * r ^ m := by
    have h := spell_length_le hr₂ (expandIter m (mask i))
    rw [expandIter_mass hc] at h
    have h' : scaleMass r (mask i) ≤ C := Finset.single_le_sum
      (fun z _ => (by positivity : 0 ≤ 2 * ((spell (mask z)).length : ℝ)).trans
        (spell_length_le hr₂ (mask z))) (Finset.mem_univ i)
    have h'' := mul_le_mul_of_nonneg_right h' (pow_nonneg hr.le m)
    change ((spell (expandIter m (mask i))).length : ℝ) ≤ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (spell (expandIter m (mask i))).length]
  let R := r ^ (j + 3)
  let M := (2 : ℝ) ^ j
  have hR : 2 * M < R := by
    calc
      2 * M < (2 : ℝ) ^ (j + 3) := by
        dsimp [M]
        rw [pow_add]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      _ ≤ R := pow_le_pow_left₀ (by norm_num) hr₂.le _
  let D := max 8 (2 * M * C / (R - 2 * M))
  have hd : 8 ≤ D := le_max_left _ _
  have hD : 2 * M * C ≤ D * (R - 2 * M) :=
    (div_le_iff₀ (sub_pos.mpr hR)).mp (le_max_right _ _)
  refine ⟨D, by linarith, ?_⟩
  intro k
  induction k with
  | zero =>
    intro labels
    refine ⟨if labels () then seed else [], ?_, ?_⟩
    · cases labels () <;> simp [seed] <;> linarith
    · intro p v
      change Unit at p
      cases p
      cases labels () <;> simp [siteWord, signal, action]
  | succ k ih =>
    intro labels
    have hlen (i : Chunk j) : ((repeatMask ((j + 3) * k) i).length : ℝ) ≤ C * R ^ k := by
      simpa [R, pow_mul] using hmask ((j + 3) * k) i
    obtain ⟨w, hl, hw⟩ := combine_sites labels (fun i => ih (fun p => labels (p, i))) hlen
    refine ⟨w, hl.trans ?_, hw⟩
    have hp : 0 ≤ R ^ k := pow_nonneg (pow_nonneg hr.le _) _
    have hmul := mul_le_mul_of_nonneg_right hD hp
    change M * (2 * (D * R ^ k) + 2 * (C * R ^ k)) ≤ D * R ^ (k + 1)
    rw [pow_succ]
    linarith

private lemma records_distinguish {j k : ℕ} {w u : Word} {l s : Sites j k → Bool}
    (hw : records w l) (hu : records u s) (he : action w = action u) : l = s := by
  funext p
  have h := (hw p [false, false, false]).symm.trans
    ((congrFun he _).trans (hu p [false, false, false]))
  have hh := List.append_cancel_left h
  cases hl : l p <;> cases hs : s p <;> rw [hl, hs] at hh <;> contradiction

private lemma many_sites {r : ℝ} (hr : 0 < r) (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0)
    (j : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ k n : ℕ, D * (r ^ (j + 3)) ^ k ≤ n →
      (2 : ℕ) ^ ((2 ^ j) ^ k) ≤ (grigBall n).ncard := by
  obtain ⟨D, hD, h⟩ := efficient_records hr hc j
  refine ⟨D, hD, fun k n hn => ?_⟩
  classical
  choose w hl hw using h k
  let F (s : Sites j k → Bool) : grigBall n :=
    ⟨action (w s), w s, by exact_mod_cast (hl s).trans hn, rfl⟩
  have hf : Function.Injective F := fun s t he =>
    records_distinguish (hw s) (hw t) (congrArg Subtype.val he)
  have instFiniteBall := (grigBall_finite n).to_subtype
  have instFiniteSites : Finite (Sites j k) := Nat.finite_of_card_ne_zero (by
    rw [sites_card]
    positivity)
  have hcard := Nat.card_le_card_of_injective F hf
  simpa [Nat.card_fun, sites_card, Set.ncard_def] using hcard

private lemma eventual_log_lower {r : ℝ} (hr : 0 < r) (hc : r ^ 3 - r ^ 2 - 2 * r - 4 = 0)
    {β : ℝ} (hβ : 0 < β) (hb : β < Real.log 2 / Real.log r) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≤ Real.log ((grigBall n).ncard) := by
  have hr₂ := (div_lt_one hr).mp (weightParam_of_root hr hc).lt_one
  have hr₁ : 1 < r := by linarith
  obtain ⟨γ, hβγ, hγα⟩ := exists_between hb
  have hγ := hβ.trans hβγ
  have hδ : 0 < Real.log 2 - γ * Real.log r :=
    sub_pos.mpr ((lt_div_iff₀ (Real.log_pos hr₁)).mp hγα)
  obtain ⟨j, hj⟩ := exists_nat_gt (3 * γ * Real.log r / (Real.log 2 - γ * Real.log r))
  have hj' := (div_lt_iff₀ hδ).mp hj
  let R := r ^ (j + 3)
  let M := (2 : ℝ) ^ j
  have hR : 1 < R := one_lt_pow₀ hr₁ (by omega)
  have hM : 0 < M := pow_pos (by norm_num) _
  have hscale : R ^ γ ≤ M := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hR) _) hM).mp
    rw [Real.log_rpow (zero_lt_one.trans hR), show Real.log R = _ from Real.log_pow r (j + 3),
      show Real.log M = _ from Real.log_pow 2 j]
    push_cast
    linarith
  obtain ⟨D, hD₁, hcount⟩ := many_sites hr hc j
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hR₀ := zero_lt_one.trans hR
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconst := Real.rpow_pos_of_pos (mul_pos hD hR₀) γ
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (γ - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβγ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((D * R) ^ γ / Real.log 2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop D] with n hgap hn
  have hn₀ := hD.trans_le hn
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near ((one_le_div hD).mpr hn) hR
  have hrad : D * R ^ k ≤ n := by
    simpa [mul_comm] using (le_div_iff₀ hD).mp hk₁
  have hv := hcount k n hrad
  have hlogn : M ^ k * Real.log 2 ≤ Real.log ((grigBall n).ncard) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((2 ^ j) ^ k : ℕ))
      (by exact_mod_cast hv : (2 : ℝ) ^ ((2 ^ j) ^ k : ℕ) ≤ (grigBall n).ncard)
    simpa [Real.log_pow, M] using hh
  have hnR : (n : ℝ) ≤ (D * R) * R ^ k := by
    have he := (div_lt_iff₀ hD).mp hk₂
    rw [pow_succ] at he
    linarith
  have hpower : (R ^ k) ^ γ = (R ^ γ) ^ k := by
    rw [← Real.rpow_natCast_mul hR₀.le, ← Real.rpow_mul_natCast hR₀.le, mul_comm]
  have hnM : (n : ℝ) ^ γ ≤ (D * R) ^ γ * M ^ k := calc
    _ ≤ ((D * R) * R ^ k) ^ γ := Real.rpow_le_rpow hn₀.le hnR hγ.le
    _ = (D * R) ^ γ * (R ^ γ) ^ k := by
      rw [Real.mul_rpow (mul_nonneg hD.le hR₀.le) (pow_nonneg hR₀.le k), hpower]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hR₀.le _) hscale k) hconst.le
  apply le_trans _ hlogn
  apply (mul_le_mul_iff_right₀ hconst).mp
  calc
    (D * R) ^ γ * (n : ℝ) ^ β ≤ ((n : ℝ) ^ (γ - β) * Real.log 2) * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog).mp hgap) (Real.rpow_nonneg hn₀.le _)
    _ = (n : ℝ) ^ γ * Real.log 2 := by
      rw [mul_right_comm, ← Real.rpow_add hn₀, sub_add_cancel]
    _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hnM hlog.le

/--
Resolved true, with the value: Erschler and Zheng proved that the volume growth `v_{G,S}(n)` of the
first Grigorchuk group satisfies `lim log log v_{G,S}(n) / log n = α₀ = log 2 / log λ₀ ≈ 0.7674`,
where `λ₀` is the positive root of `X³ - X² - 2X - 4`. Source: AimPL: Amenability of discrete
groups, Problem 3.6, http://aimpl.org/amenablediscrete/3/; resolution: A. Erschler and T. Zheng,
Growth of periodic Grigorchuk groups, Invent. Math. 219 (2020), 1069-1155, arXiv:1802.09077,
abstract and Section 1 (Theorem A, the matching lower bound, with Bartholdi's upper bound): for the
first Grigorchuk group G, lim_{n→∞} log log v_{G,S}(n) / log n = α₀ = log 2 / log λ₀ ≈ 0.7674, λ₀
the positive root of X³ - X² - 2X - 4, https://doi.org/10.1007/s00222-019-00922-0.
-/
public theorem grigorchukGrowthExponent_holds : grigorchukGrowthExponent := by
  intro r hr hc
  have hn : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact_mod_cast (by omega : 1 < n)
  let α := Real.log 2 / Real.log r
  have hr₂ := (div_lt_one hr).mp (weightParam_of_root hr hc).lt_one
  have hα : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log ((grigBall n).ncard) := by
    filter_upwards [hn, eventual_log_lower hr hc (half_pos hα) (half_lt_self hα)] with n hn hh
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).trans_le hh
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨β, hβ₁, hβ₂⟩ := exists_between (max_lt ha hα)
    filter_upwards [eventual_log_lower hr hc ((le_max_right _ _).trans_lt hβ₁) hβ₂, hn] with n h hn
    have hn₀ := zero_lt_one.trans hn
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn₀ β) h
    rw [Real.log_rpow hn₀] at hh
    exact ((le_max_left _ _).trans_lt hβ₁).trans_le ((le_div_iff₀ (Real.log_pos hn)).mpr hh)
  · intro b hb
    obtain ⟨C, hC, hu⟩ := grigBall_log_upper hr hc
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - α)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_gt_atTop C, hn, hpos] with n h hn hp
    have hn₀ := zero_lt_one.trans hn
    have hn' : 1 ≤ n := by exact_mod_cast hn.le
    have hh : Real.log ((grigBall n).ncard) < (n : ℝ) ^ b := calc
      _ ≤ C * (n : ℝ) ^ α := hu n hn'
      _ < (n : ℝ) ^ (b - α) * (n : ℝ) ^ α :=
        mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hn₀ _)
      _ = _ := by rw [← Real.rpow_add hn₀, sub_add_cancel]
    have hlog := Real.log_lt_log hp hh
    rw [Real.log_rpow hn₀] at hlog
    exact (div_lt_iff₀ (Real.log_pos hn)).mpr hlog

end MathlibExt.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108Wanted
