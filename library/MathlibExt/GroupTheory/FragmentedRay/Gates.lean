/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Markers
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Boolean gates and a lower bound for growth

A commutator intersects two gate supports. Five layers allow the input cycles to share just
one letter. Balancing the intersections makes the cost of singling out one site among `n`
polynomial, and the choices of which sites to change give exponentially many actions.
-/

@[expose] public section
noncomputable section
namespace FragmentedRay
open Equiv Filter Topology

variable {S T : Set ℕ} {g h : Perm Point} {m n : ℕ}

/-- Apply a base permutation on all five layers. -/
def horizontal (f : Perm ℕ) : Perm Point := Equiv.prodCongr f (Equiv.refl _)

/-- Pulling a gate back along a base permutation conjugates it by the all-layer copy. -/
theorem gate_preimage (S : Set ℕ) (σ : Perm (Fin 5)) (f : Perm ℕ) :
    gate (f ⁻¹' S) σ = (horizontal f)⁻¹ * gate S σ * horizontal f := by
  apply Perm.ext
  rintro ⟨x, i⟩
  change gate (f ⁻¹' S) σ (x, i) = (horizontal f)⁻¹ (gate S σ (f x, i))
  simp [gate_apply, horizontal]
  rfl

/-- The inverse gate has the same support condition and inverse layer permutation. -/
theorem gate_inv (S : Set ℕ) (σ : Perm (Fin 5)) : (gate S σ)⁻¹ = gate S σ⁻¹ := rfl

set_option maxHeartbeats 1000000 in
-- Checking the commutator on the five possible layers expands eight swaps in each case.
private theorem factor (a b c : Fin 5) : ∃ i j k l u v : Fin 5,
    cycle a b c = cycle i j k * cycle l u v * (cycle i j k)⁻¹ * (cycle l u v)⁻¹ := by
  by_cases h : [a, b, c].Nodup
  · have all : ∀ x y z : Fin 5, [x, y, z].Nodup →
        ∃ d e : Fin 5, [x, y, z, d, e].Nodup := by decide
    obtain ⟨d, e, H⟩ := all _ _ _ h
    refine ⟨a, b, d, a, c, e, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at H
    have h₁ : [a, b, d].Nodup := by simp; tauto
    have h₂ : [a, c, e].Nodup := by simp; tauto
    simp only [cycle, ite_eq_left h, ite_eq_left h₁, ite_eq_left h₂]
    apply Perm.ext
    intro x
    have t : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by omega
    rcases t with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Perm.mul_apply, mul_inv_rev, swap_inv, swap_apply_def] <;> grind
  · exact ⟨a, a, a, a, a, a, by simp [cycle, h]⟩

/-- A cycle over an intersection factors as a commutator of cycles over the two input sets,
including the case of a repeated label, when the output is the identity. -/
theorem gate_inter (S T : Set ℕ) (a b c : Fin 5) :
    ∃ i j k l u v : Fin 5, let A := gate S (cycle i j k); let B := gate T (cycle l u v)
    gate (S ∩ T) (cycle a b c) = A * B * A⁻¹ * B⁻¹ := by
  obtain ⟨i, j, k, l, u, v, h⟩ := factor a b c
  refine ⟨i, j, k, l, u, v, ?_⟩
  dsimp only
  apply Perm.ext
  rintro ⟨x, t⟩
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
    simp [Perm.mul_apply, gate_inv, gate_apply, hs, ht, h, -cycle_inv]

private def Cost (g : Perm Point) (n : ℕ) : Prop :=
  ∃ a : rayGroup, a.val = g ∧ family.wordLength a ≤ n

private theorem Cost.mono (a : Cost g n) (b : n ≤ m) : Cost g m := by
  obtain ⟨x, rfl, hx⟩ := a
  exact ⟨x, rfl, hx.trans b⟩

private theorem Cost.mul (a : Cost g n) (b : Cost h m) : Cost (g * h) (n + m) := by
  obtain ⟨x, rfl, hx⟩ := a
  obtain ⟨y, rfl, hy⟩ := b
  exact ⟨x * y, rfl, (family.wordLength_mul_le x y).trans (Nat.add_le_add hx hy)⟩

private theorem Cost.inv (a : Cost g n) : Cost g⁻¹ n := by
  obtain ⟨x, rfl, hx⟩ := a
  exact ⟨x⁻¹, rfl, by rwa [family.wordLength_inv]⟩

private theorem Cost.mem (a : Cost g n) : g ∈ rayGroup := by
  obtain ⟨x, rfl, _⟩ := a
  exact x.property

private theorem cost_one : Cost 1 0 := ⟨1, rfl, family.wordLength_one.le⟩

private theorem letter_cost (h : g ∈ alphabet) : Cost g 1 := by
  let x : rayGroup := ⟨g, Subgroup.subset_closure h⟩
  let i : (rayGroup.subtype ⁻¹' alphabet : Set rayGroup) := ⟨x, h⟩
  refine ⟨x, rfl, (family.wordLength_le_iff x).mpr ⟨[(i, true)], le_rfl, ?_⟩⟩
  rw [Group.Generators.wordProd_cons, Group.Generators.wordProd_nil, mul_one]
  rfl

private theorem horizontal_cost (j : Fin 4) : Cost (horizontal (move j)) 5 := by
  have t (i : Fin 5) : Cost (transport j i) 1 := letter_cost (Or.inl ⟨(j, i), rfl⟩)
  have he : horizontal (move j) = transport j 0 * transport j 1 * transport j 2 *
      transport j 3 * transport j 4 := by
    apply Perm.ext
    rintro ⟨x, i⟩
    fin_cases i <;> simp [horizontal, transport, Perm.mul_apply]
  rw [he]
  exact ((((t 0).mul (t 1)).mul (t 2)).mul (t 3)).mul (t 4)

/-- The all-layer copy of each base matching belongs to the ray group. -/
theorem horizontal_mem (j : Fin 4) : horizontal (move j) ∈ rayGroup :=
  (horizontal_cost j).mem

private def Cheap (S : Set ℕ) (n : ℕ) := ∀ a b c, Cost (gate S (cycle a b c)) n

private theorem raw (d : Bool) : Cheap (if d then marked else Set.univ) 1 := by
  exact fun a b c => letter_cost (Or.inr ⟨(d, a, b, c), rfl⟩)

private theorem Cheap.compl (h : Cheap S n) : Cheap Sᶜ (1 + n) := by
  intro a b c
  have e : gate Sᶜ (cycle a b c) = gate Set.univ (cycle a b c) * (gate S (cycle a b c))⁻¹ := by
    apply Perm.ext
    rintro ⟨x, i⟩
    by_cases hx : x ∈ S <;> simp [gate_apply, gate_inv, Perm.mul_apply, hx, -cycle_inv]
  rw [e]
  exact (raw false a b c).mul (h a b c).inv

private theorem Cheap.pull (h : Cheap S n) (j : Fin 4) : Cheap (move j ⁻¹' S) (n + 10) := by
  intro a b c
  rw [gate_preimage]
  have f := horizontal_cost j
  exact ((f.inv.mul (h a b c)).mul f).mono (by omega)

private theorem Cheap.inter (h : Cheap S n) (f : Cheap T m) : Cheap (S ∩ T) (2 * (n + m)) := by
  intro a b c
  obtain ⟨i, j, k, l, u, v, e⟩ := gate_inter S T a b c
  dsimp only at e
  rw [e]
  have A := h i j k
  have B := f l u v
  exact (((A.mul B).mul A.inv).mul B.inv).mono (by omega)

/-- A layer cycle over any visible set belongs to the ray group. -/
theorem Visible.gate_mem (h : Visible S) (a b c : Fin 5) : gate S (cycle a b c) ∈ rayGroup := by
  suffices ∃ n, Cheap S n by
    obtain ⟨n, f⟩ := this
    exact (f a b c).mem
  induction h with
  | all => exact ⟨_, raw false⟩
  | mark => exact ⟨_, raw true⟩
  | compl _ ih => exact ⟨_, ih.choose_spec.compl⟩
  | inter _ _ ih ig => exact ⟨_, ih.choose_spec.inter ig.choose_spec⟩
  | pull j _ ih => exact ⟨_, ih.choose_spec.pull j⟩

private theorem literal (x y : ℕ) (hx : x < n) :
    ∃ S : Set ℕ, Cheap S (322 * n) ∧ x ∈ S ∧ (y < n → y ∈ S → y = x) := by
  by_cases e : y < n ∧ x ≠ y
  · obtain ⟨l, hl, h⟩ := separate hx e.1 e.2
    have test (l : List (Fin 4)) : Cheap (route l ⁻¹' marked) (1 + 10 * l.length) := by
      induction l with
      | nil => exact raw true
      | cons j l ih =>
        rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
        exact ih.pull j
    by_cases a : route l x ∈ marked
    · refine ⟨_, fun i j k => (test l i j k).mono (by omega), a, ?_⟩
      exact fun _ b => (h (iff_of_true a b)).elim
    · refine ⟨_, fun i j k => ((test l).compl i j k).mono (by omega), a, ?_⟩
      exact fun _ b => (h (iff_of_false a b)).elim
  · refine ⟨Set.univ, fun i j k => (raw false i j k).mono (by omega), Set.mem_univ _, ?_⟩
    intro _ _
    omega

private theorem isolate (x : ℕ) (hx : x < n) (a j : ℕ) :
    ∃ S : Set ℕ, Cheap S (322 * n * 4 ^ j) ∧ x ∈ S ∧
      ∀ y < n, a ≤ y → y < a + 2 ^ j → y ∈ S → y = x := by
  induction j generalizing a with
  | zero =>
    obtain ⟨S, h, e, r⟩ := literal x a hx
    refine ⟨S, by simpa using h, e, ?_⟩
    intro y hy ha hb
    have : y = a := by omega
    subst y
    exact r hy
  | succ j ih =>
    obtain ⟨S, h, e, r⟩ := ih a
    obtain ⟨T, g, f, s⟩ := ih (a + 2 ^ j)
    refine ⟨S ∩ T, ?_, ⟨e, f⟩, ?_⟩
    · rw [show 322 * n * 4 ^ (j + 1) = 2 * (322 * n * 4 ^ j + 322 * n * 4 ^ j) by
        rw [pow_succ]; ring]
      exact h.inter g
    · intro y hy ha hb ht
      rw [pow_succ] at hb
      rcases lt_or_ge y (a + 2 ^ j) with l | l
      · exact r y hy ha l ht.1
      · exact s y hy l (by omega) ht.2

private theorem patterns (j : ℕ) (f : Fin (2 ^ j) → Bool) :
    ∃ g : rayGroup, family.wordLength g ≤ 322 * (2 ^ j) ^ 4 ∧
      ∀ x : Fin (2 ^ j), g.val (x.val, 0) = (x.val, if f x then 1 else 0) := by
  let C := 322 * (2 ^ j) * 4 ^ j
  have set (A : Finset (Fin (2 ^ j))) : ∃ g : Perm Point, Cost g (C * A.card) ∧
      ∀ x : Fin (2 ^ j), g (x.val, 0) = (x.val, if x ∈ A then 1 else 0) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by simpa using cost_one, by simp⟩
    | @insert x A hn ih =>
      obtain ⟨g, hg, eg⟩ := ih
      obtain ⟨S, hs, e, u⟩ := isolate x.val x.isLt 0 j
      refine ⟨gate S (cycle 0 1 2) * g, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hn, Nat.mul_succ, add_comm]
        exact (hs 0 1 2).mul hg
      · intro y
        rw [Perm.mul_apply, eg]
        by_cases h : y = x
        · subst y
          have c : cycle 0 1 2 0 = 1 := by decide
          simp [gate_apply, e, hn, c]
        · have out : y.val ∉ S := fun hy => h (Fin.ext (u _ y.isLt (Nat.zero_le _)
            (by simp) hy))
          simp [gate_apply, out, h]
  let A := Finset.univ.filter fun x => f x = true
  obtain ⟨g, hg, e⟩ := set A
  have le : C * A.card ≤ 322 * (2 ^ j) ^ 4 := by
    have t : A.card ≤ 2 ^ j := by simpa using Finset.card_le_univ A
    apply (Nat.mul_le_mul_left C t).trans
    unfold C
    rw [show (4 : ℕ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm j, pow_mul]; rfl]
    exact le_of_eq (by ring)
  obtain ⟨a, rfl, ha⟩ := hg
  exact ⟨a, ha.trans le, fun x => by simpa [A] using e x⟩

/-- At dyadic `n = 2^j`, the ball of radius `322 n^4` contains at least `2^n` elements. -/
theorem growth_lower (j : ℕ) : 2 ^ (2 ^ j) ≤ family.growth (322 * (2 ^ j) ^ 4) := by
  choose f hf using patterns j
  have := family.finite_wordLength_le (322 * (2 ^ j) ^ 4)
  let F : (Fin (2 ^ j) → Bool) → {g : rayGroup // family.wordLength g ≤ 322 * (2 ^ j) ^ 4} :=
    fun a => ⟨f a, (hf a).1⟩
  have h : Function.Injective F := by
    intro a b e
    have eq : f a = f b := congrArg Subtype.val e
    funext x
    have u := (hf a).2 x
    rw [eq, (hf b).2 x] at u
    cases ha : a x <;> cases hb : b x <;> simp [ha, hb] at u ⊢
  unfold Group.Generators.growth
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective F h

/-- No polynomial bounds the word balls of the five-layer generating family. -/
theorem not_polynomial : ¬ family.HasPolynomialGrowth := by
  rintro ⟨_, C, d, bound⟩
  have t := tendsto_pow_const_div_const_pow_of_one_lt (4 * d) (by norm_num : (1 : ℝ) < 2)
  have u := (t.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))).const_mul
    ((C : ℝ) * 323 ^ d)
  rw [mul_zero] at u
  obtain ⟨j, hj⟩ := (u.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  let m := (2 : ℕ) ^ j
  have hm : 1 ≤ m ^ 4 := by unfold m; exact one_le_pow₀ (one_le_pow₀ (by decide))
  have h : 2 ^ m ≤ C * (323 * m ^ 4) ^ d := by
    apply ((growth_lower j).trans (bound _)).trans
    change C * (322 * m ^ 4 + 1) ^ d ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow, ← pow_mul, ← mul_assoc] at h
  change (C : ℝ) * 323 ^ d * ((m : ℝ) ^ (4 * d) / 2 ^ m) < 1 at hj
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hj
  exact hj.not_ge (by exact_mod_cast h)

end FragmentedRay
