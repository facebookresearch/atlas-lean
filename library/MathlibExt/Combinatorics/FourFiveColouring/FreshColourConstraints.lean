/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fresh colours avoiding sparse equality constraints

A pair constraint forbids equal colours on two coordinates; a square constraint forbids two
simultaneous equalities on four distinct coordinates. The finite asymmetric local lemma gives
a colouring that avoids every constraint when each coordinate occurs in few of either kind.
-/

@[expose] public section

namespace FourFiveColouring

namespace FreshColourConstraints

open Finset
open MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneralWanted

/-- **Pair and square equality obstructions.** An obstruction on coordinates $E$ specifies either
an ordered pair of distinct coordinates or four distinct coordinates $(a,b,c,d)$ grouped as
$(a,b)$ and $(c,d)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
inductive Clash (E : Type*) where
  -- The two coordinates have equal colours.
  | pair (v : Fin 2 ↪ E)
  -- The first pair and the second pair both have equal colours.
  | square (v : Fin 4 ↪ E)

/-- **Coordinates inspected by an obstruction.** The support is the image of the injection
specifying its coordinates, so its cardinality is $2$ for a pair and $4$ for a square.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Clash.support {E : Type*} [DecidableEq E] : Clash E → Finset E
  | .pair v => univ.image v
  | .square v => univ.image v

/-- **Distinguishing the two kinds of obstructions.** For an obstruction on $k$ distinct
coordinates, the square indicator is true for $k=4$ and false for $k=2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Clash.isSquare {E : Type*} : Clash E → Bool
  | .pair _ => false
  | .square _ => true

/-- **Occurrence of a colour equality obstruction.** A pair occurs when $x(a)=x(b)$. A square
occurs when $x(a)=x(b)$ and $x(c)=x(d)$; colours from different pairs need not differ.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Clash.Occurs {E C : Type*} (s : Clash E) (x : E → C) : Prop :=
  match s with
  | .pair v => x (v 0) = x (v 1)
  | .square v => x (v 0) = x (v 1) ∧ x (v 2) = x (v 3)

private noncomputable def mass {Ω : Type*} [Fintype Ω] (m : ℝ) (Q : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if Q ω then m else 0

private theorem mass_eq_sum {Ω : Type*} [Fintype Ω] (m : ℝ) (Q : Ω → Prop) [DecidablePred Q] :
    mass m Q = ∑ ω, if Q ω then m else 0 := by
  unfold mass
  refine sum_congr rfl fun ω _ => ?_
  by_cases hh : Q ω <;> simp [hh]

private theorem factor_one {E : Type*} [Fintype E] [DecidableEq E] {t : ℕ} (ht : 0 < t) (m : ℝ)
    (Q : (E → Fin t) → Prop) {a b : E} (hne : b ≠ a)
    (hQ : ∀ x y, (∀ j, j ≠ a → x j = y j) → (Q x ↔ Q y)) :
    mass m (fun x => x a = x b ∧ Q x) = (t : ℝ)⁻¹ * mass m Q := by
  classical
  let R := {j : E // j ≠ a} → Fin t
  let L := Equiv.piSplitAt a (fun _ => Fin t)
  let make (s : Fin t) (r : R) := L.symm (s,r)
  have splitSum (H : (E → Fin t) → ℝ) : (∑ x, H x) = ∑ r : R, ∑ s : Fin t, H (make s r) := by
    rw [← L.symm.sum_comp H, Fintype.sum_prod_type, sum_comm]
  have ha (s : Fin t) (r : R) : make s r a = s := by simp [make, L, Equiv.piSplitAt_symm_apply]
  have hb (s : Fin t) (r : R) (j : E) (hj : j ≠ a) : make s r j = r ⟨j,hj⟩ := by
    simp [make, L, Equiv.piSplitAt_symm_apply, hj]
  unfold mass
  rw [splitSum, splitSum (fun x => if Q x then m else 0), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  let s₀ := r ⟨b,hne⟩
  have hq (s : Fin t) : Q (make s r) ↔ Q (make s₀ r) := hQ _ _ fun j hj => by
    rw [hb _ _ j hj, hb _ _ j hj]
  by_cases h : Q (make s₀ r)
  · have h' (s : Fin t) := (hq s).mpr h
    simp only [ha, hb _ _ b hne, h', and_true, ite_true, sum_ite_eq', mem_univ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_mul]
  · have h' (s : Fin t) : ¬ Q (make s r) := fun hs => h ((hq s).mp hs)
    simp [h']

private noncomputable def rate {E : Type*} (t : ℕ) (s : Clash E) : ℝ :=
  if s.isSquare then (t : ℝ)⁻¹ ^ 2 else (t : ℝ)⁻¹

private theorem clash_factor {E : Type*} [Fintype E] [DecidableEq E] {t : ℕ} (ht : 0 < t)
    (s : Clash E) (m : ℝ) (Q : (E → Fin t) → Prop)
    (hQ : ∀ a ∈ s.support, ∀ x y, (∀ j, j ≠ a → x j = y j) → (Q x ↔ Q y)) :
    mass m (fun x => s.Occurs x ∧ Q x) = rate t s * mass m Q := by
  cases s with
  | pair v =>
    exact factor_one ht m Q (v.injective.ne (by decide : (1 : Fin 2) ≠ 0))
      (hQ _ (mem_image.mpr ⟨0, mem_univ _, rfl⟩))
  | square v =>
    let R (x : E → Fin t) := x (v 2) = x (v 3) ∧ Q x
    have hr (x y : E → Fin t) (h : ∀ j, j ≠ v 0 → x j = y j) : R x ↔ R y := by
      unfold R
      rw [h _ (v.injective.ne (by decide : (2 : Fin 4) ≠ 0)),
        h _ (v.injective.ne (by decide : (3 : Fin 4) ≠ 0))]
      exact and_congr_right fun _ => hQ _ (mem_image.mpr ⟨0, mem_univ _, rfl⟩) x y h
    have h₁ := factor_one ht m R (v.injective.ne (by decide : (1 : Fin 4) ≠ 0)) hr
    have h₂ := factor_one ht m Q (v.injective.ne (by decide : (3 : Fin 4) ≠ 2))
      (hQ _ (mem_image.mpr ⟨2, mem_univ _, rfl⟩))
    change mass m R = _ at h₂
    rw [h₂] at h₁
    simpa only [Clash.Occurs, and_assoc, rate, Clash.isSquare, ite_true, R, pow_two, mul_assoc]
      using h₁

private theorem occurs_congr {E C : Type*} [DecidableEq E] {s : Clash E} (x y : E → C)
    (h : ∀ a ∈ s.support, x a = y a) : s.Occurs x ↔ s.Occurs y := by
  cases s with
  | pair v =>
    have he (j : Fin 2) := h (v j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    simp only [Clash.Occurs, he]
  | square v =>
    have he (j : Fin 4) := h (v j) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    simp only [Clash.Occurs, he]

private theorem prod_avoid_ge {I : Type*} (x : I → ℝ) (hx₀ : ∀ i, 0 ≤ x i)
    (hx₁ : ∀ i, x i < 1) (S : Finset I) :
    1 - ∑ j ∈ S, x j ≤ ∏ j ∈ S, (1 - x j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    calc
      _ ≤ (1 - x a) * (1 - ∑ j ∈ S, x j) := by
        nlinarith [mul_nonneg (hx₀ a) (sum_nonneg (s := S) (fun j _ => hx₀ j))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx₁ _).le)

private def depGraph {E I : Type*} [DecidableEq E] (C : I → Clash E) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ¬ Disjoint (C i).support (C j).support
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem neighbor_load {E I : Type*} [DecidableEq E] [Fintype I]
    (C : I → Clash E) (x : I → ℝ) (hx₀ : ∀ j, 0 ≤ x j)
    (hload : ∀ a : E, (∑ j with a ∈ (C j).support, x j) ≤ 1 / 8) (i : I)
    [DecidableRel (depGraph C).Adj] :
    (∑ j ∈ (depGraph C).neighborFinset i, x j) ≤ 1 / 2 := by
  classical
  let N := (depGraph C).neighborFinset i
  let S := (C i).support
  have hs : S.card ≤ 4 := by
    dsimp [S]
    cases C i with
    | pair v => exact (card_image_le).trans (by simp)
    | square v => exact (card_image_le).trans (by simp)
  calc
    _ ≤ ∑ j ∈ N, ∑ a ∈ S, if a ∈ (C j).support then x j else 0 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp (((depGraph C).mem_neighborFinset i j).mp hj).2
      have hpos (s : E) : 0 ≤ (if s ∈ (C j).support then x j else 0) := by
        split <;> first | exact hx₀ j | exact le_rfl
      exact (ite_eq_left (t := x j) (e := 0) ha').symm.le.trans
        (single_le_sum (fun s _ => hpos s) ha)
    _ ≤ ∑ a ∈ S, ∑ j with a ∈ (C j).support, x j := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ N))
        (fun j _ _ => hx₀ j)
    _ ≤ ∑ _a ∈ S, (1 / 8 : ℝ) := sum_le_sum fun a _ => hload a
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have h : (S.card : ℝ) ≤ 4 := by exact_mod_cast hs
      linarith

private theorem exists_avoiding_of_load {E I : Type*} [Finite E] [DecidableEq E] [Fintype I]
    (C : I → Clash E) {t : ℕ} (ht : 3 ≤ t)
    (hload : ∀ a : E, (∑ j with a ∈ (C j).support, 2 * rate t (C j)) ≤ 1 / 8) :
    ∃ ω : E → Fin t, ∀ i, ¬ (C i).Occurs ω := by
  classical
  let instEdges := Fintype.ofFinite E
  let Ω := E → Fin t
  let m : ℝ := (Fintype.card Ω : ℝ)⁻¹
  let A (i : I) : Set Ω := {ω | (C i).Occurs ω}
  let x (i : I) := 2 * rate t (C i)
  let G := depGraph C
  have ht₀ : 0 < t := by omega
  have ht' : (2 : ℝ) < t := by exact_mod_cast (show 2 < t by omega)
  have hcard : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => (⟨0, ht₀⟩ : Fin t)⟩ : 0 < Fintype.card Ω)
  have hnorm : (∑ _ω : Ω, m) = 1 := by simp [m, mul_inv_cancel₀ hcard.ne']
  have hr₀ (i : I) : 0 ≤ rate t (C i) := by unfold rate; split <;> positivity
  have hx₀ (i : I) : 0 ≤ x i := mul_nonneg (by norm_num) (hr₀ i)
  have hx₁ (i : I) : x i < 1 := by
    have hti : (t : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hrate : rate t (C i) ≤ (t : ℝ)⁻¹ := by
      unfold rate
      split
      · exact (sq (t : ℝ)⁻¹).symm ▸ (mul_le_of_le_one_right (by positivity) hti)
      · exact le_rfl
    have hlt : 2 * (t : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact ht'
    dsimp [x]
    linarith
  have hmass (i : I) : mass m ((C i).Occurs (C := Fin t)) = rate t (C i) := by
    have h := clash_factor ht₀ (C i) m (fun _ => True) (by simp)
    have htrue : mass m (fun _ : E → Fin t => True) = 1 := by
      simp only [mass, ite_true]
      exact hnorm
    rw [htrue, mul_one] at h
    simpa only [and_true] using h
  have hdep (i : I) (S : Finset I) (hs : ∀ j ∈ S, j ∉ insert i (G.neighborSet i)) :
      mass m (fun ω : Ω => ω ∈ A i ∧ ∀ j ∈ S, ω ∈ A j) =
        mass m (fun ω : Ω => ω ∈ A i) * mass m (fun ω : Ω => ∀ j ∈ S, ω ∈ A j) := by
    change _ = mass m ((C i).Occurs (C := Fin t)) * _
    rw [hmass]
    apply clash_factor
    · exact ht₀
    · intro a ha ω ω' heq
      have he (j : I) (hj : j ∈ S) : (C j).Occurs ω ↔ (C j).Occurs ω' := by
        apply occurs_congr
        intro b hb
        apply heq b
        rintro rfl
        have hji : i ≠ j := fun hij => hs j hj (Set.mem_insert_iff.mpr (Or.inl hij.symm))
        exact hs j hj (Set.mem_insert_iff.mpr (Or.inr (show G.Adj i j from
          ⟨hji, not_disjoint_iff.mpr ⟨b, ha, hb⟩⟩)))
      exact forall_congr' fun j => forall_congr' fun hj => he j hj
  have hbound (i : I) : mass m (fun ω : Ω => ω ∈ A i) ≤
      x i * ∏ j ∈ G.neighborFinset i, (1 - x j) := by
    change mass m ((C i).Occurs (C := Fin t)) ≤ _
    rw [hmass]
    have h₁ := neighbor_load C x hx₀ hload i
    have h₂ := prod_avoid_ge x hx₀ hx₁ (G.neighborFinset i)
    change (∑ j ∈ G.neighborFinset i, x j) ≤ 1 / 2 at h₁
    have hp : 1 / 2 ≤ ∏ j ∈ G.neighborFinset i, (1 - x j) := by linarith
    calc
      _ = x i * (1 / 2) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (hx₀ i)
  have h := lovasz_local_lemma_general_finite
    (Ω := Ω) (fun _ => m) (fun _ => inv_nonneg.mpr hcard.le) hnorm A G
    (fun i S hS => by
      calc
        _ = mass m (fun ω : Ω => ω ∈ A i ∧ ∀ j ∈ S, ω ∈ A j) := (mass_eq_sum ..).symm
        _ = _ := hdep i S hS
        _ = _ := congrArg₂ (· * ·) (mass_eq_sum ..) (mass_eq_sum ..)) x hx₀ hx₁
    (fun i => by simpa only [mass] using hbound i)
  have hpos := (prod_pos (s := univ) fun i _ => sub_pos.mpr (hx₁ i)).trans_le h
  by_contra hn
  have noGood (ω : Ω) : ¬ (∀ i, ω ∉ A i) := fun hg => hn ⟨ω, hg⟩
  simp [noGood] at hpos

private theorem load_arith {t D p b : ℕ} (ht : 0 < t) (htD : 50 * D ≤ t)
    (hp : p ≤ 3 * D) (hb : b ≤ D ^ 2) :
    (p : ℝ) * (2 * (t : ℝ)⁻¹) + (b : ℝ) * (2 * (t : ℝ)⁻¹ ^ 2) ≤ 1 / 8 := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have h₁ : 50 * (D : ℝ) ≤ t := by exact_mod_cast htD
  have h₂ : (p : ℝ) ≤ 3 * D := by exact_mod_cast hp
  have h₃ : (b : ℝ) ≤ D ^ 2 := by exact_mod_cast hb
  calc
    _ = (2 * (p : ℝ) * t + 2 * b) / (t : ℝ) ^ 2 := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (sq_pos_of_pos ht')]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) ht'.le,
        mul_nonneg (sub_nonneg.mpr h₁) hD, mul_nonneg (sub_nonneg.mpr h₂) ht'.le,
        h₃, sq_nonneg (D : ℝ)]

/-- **Avoiding sparse equality constraints.** For a finite indexed family of obstructions on
finite coordinates, assume each coordinate belongs to at most $3D$ pair obstructions and $D^2$
square obstructions. For $t\geq3$ and $t\geq50D$ there is a $t$-colour assignment avoiding every
obstruction.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem exists_avoiding {E I : Type*} [Finite E] [DecidableEq E] [Fintype I]
    (C : I → Clash E) {t D : ℕ} (ht : 3 ≤ t) (htD : 50 * D ≤ t)
    (hp : ∀ a, (univ.filter fun i => a ∈ (C i).support ∧ (C i).isSquare = false).card ≤ 3 * D)
    (hb : ∀ a, (univ.filter fun i => a ∈ (C i).support ∧ (C i).isSquare = true).card ≤ D ^ 2) :
    ∃ ω : E → Fin t, ∀ i, ¬ (C i).Occurs ω := by
  classical
  apply exists_avoiding_of_load C ht
  intro a
  let S := univ.filter fun i => a ∈ (C i).support
  let P := S.filter fun i => (C i).isSquare = false
  let B := S.filter fun i => ¬ (C i).isSquare = false
  have hp' : P.card ≤ 3 * D := by simpa only [P, S, filter_filter] using hp a
  have hb' : B.card ≤ D ^ 2 := by simpa [B, S, filter_filter] using hb a
  change ∑ i ∈ S, 2 * rate t (C i) ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun i => (C i).isSquare = false)]
  change (∑ i ∈ P, _) + (∑ i ∈ B, _) ≤ _
  have hP : (∑ i ∈ P, 2 * rate t (C i)) = P.card * (2 * (t : ℝ)⁻¹) := by
    calc
      _ = ∑ _i ∈ P, (2 * (t : ℝ)⁻¹) := sum_congr rfl fun i hi => by
        simp [rate, (mem_filter.mp hi).2]
      _ = _ := by simp
  have hB : (∑ i ∈ B, 2 * rate t (C i)) = B.card * (2 * (t : ℝ)⁻¹ ^ 2) := by
    calc
      _ = ∑ _i ∈ B, (2 * (t : ℝ)⁻¹ ^ 2) := sum_congr rfl fun i hi => by
        have hh : (C i).isSquare = true := Bool.eq_true_of_not_eq_false (mem_filter.mp hi).2
        simp [rate, hh]
      _ = _ := by simp
  rw [hP, hB]
  exact load_arith (by omega) htD hp' hb'

end FreshColourConstraints

/-- **Classification of a pair obstruction.** On an ordered pair of distinct coordinates $(a,b)$,
the square indicator is false.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.isSquare.eq_1

/-- **Equality event on two disjoint pairs.** On four distinct coordinates $a,b,c,d$, the square
obstruction occurs exactly when $x(a)=x(b)$ and $x(c)=x(d)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.Occurs.eq_2

/-- **Classification of a square obstruction.** On four distinct coordinates $(a,b,c,d)$ grouped
as two pairs, the square indicator is true.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.isSquare.eq_2

/-- **Equality event on a pair.** On an ordered pair of distinct coordinates $a,b$, the
obstruction occurs exactly when $x(a)=x(b)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.Occurs.eq_1

/-- **Support of an equality pair.** If an obstruction is given by distinct coordinates $a,b$,
its support is the set $\{a,b\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.support.eq_1

/-- **Support of a square obstruction.** If the four coordinates of the two disjoint pairs are
$a,b,c,d$, the support is $\{a,b,c,d\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application. -/
add_decl_doc FreshColourConstraints.Clash.support.eq_2

end FourFiveColouring
