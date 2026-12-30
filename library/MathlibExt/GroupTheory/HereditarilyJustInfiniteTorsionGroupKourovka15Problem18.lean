/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.NoncommRing

/-!
# A hereditarily just infinite torsion group (Kourovka Notebook Problem 15.18(a))

Some finitely generated hereditarily just infinite group is a torsion group:
`fgHereditarilyJustInfiniteTorsionGroup_holds`.

Here a group is hereditarily just infinite if it is infinite and residually finite and each of its
nontrivial normal subgroups is just infinite. That the group is infinite is part of the definition,
because the trivial group has no nontrivial normal subgroup.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.18 (L. Bartholdi, R. I.
Grigorchuk, Z. Šunić) (not read; unverified). UnsolvedMath record UM-00701106 (`KOU-15.18`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The proof is derived here.
-/

namespace MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted

@[expose] public section

/-- **Kourovka 15.18(a): hereditarily just infinite torsion groups.** The proposition that there
exists a finitely generated hereditarily just infinite group $G$ that is a torsion group, i.e.
every element of $G$ has finite order. -/
def fgHereditarilyJustInfiniteTorsionGroup : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsHereditarilyJustInfinite G ∧ ∀ g : G, IsOfFinOrder g

end

open Finset Polynomial
open FreeAlgebra (ι lift lift_ι_apply)

local notation "𝔽₂" => ZMod 2
local notation "𝔽₂⟨X⟩" => FreeAlgebra (ZMod 2) (Fin 3)
local notation "WordFun" => List (Fin 3) → ZMod 2

/-! ### Graded rings with three generators of degree one -/

section graded

variable {S : Type*} [Ring S]

/-- The product of the elements `x i` along a word. -/
private def word (x : Fin 3 → S) (w : List (Fin 3)) : S := (w.map x).prod

private theorem word_cons (x : Fin 3 → S) (i : Fin 3) (w : List (Fin 3)) :
    word x (i :: w) = x i * word x w := by simp [word]

private theorem word_append (x : Fin 3 → S) (u v : List (Fin 3)) :
    word x (u ++ v) = word x u * word x v := by simp [word]

/-- In the ring `S` we have `2 = 0`, every element is a sum of products of the elements `x 0`,
`x 1`, `x 2`, and `S` is graded with these elements in degree one: `γ` sends an element to the
polynomial whose coefficients are its homogeneous components. -/
private structure IsGradedBy (x : Fin 3 → S) (γ : S →+* S[X]) : Prop where
  two : (2 : S) = 0
  gen : ∀ a : S, a ∈ AddSubgroup.closure (Set.range (word x))
  letter : ∀ i, γ (x i) = monomial 1 (x i)

variable {x : Fin 3 → S} {γ : S →+* S[X]}

private theorem IsGradedBy.map_word (h : IsGradedBy x γ) (w : List (Fin 3)) :
    γ (word x w) = monomial w.length (word x w) := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    rw [word_cons, map_mul, h.letter, ih, monomial_mul_monomial, List.length_cons, add_comm 1]

/-- A homogeneous component is a sum of words. -/
private theorem IsGradedBy.coeff_mem (h : IsGradedBy x γ) (a : S) (n : ℕ) :
    (γ a).coeff n ∈ AddSubgroup.closure {y | ∃ w : List (Fin 3), w.length = n ∧ y = word x w} := by
  have ha := h.gen a
  induction ha using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [h.map_word, coeff_monomial_apply]
    split_ifs with hw
    · exact AddSubgroup.subset_closure ⟨w, hw, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero, coeff_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, coeff_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg, coeff_neg]; exact neg_mem hy

/-- A homogeneous component is homogeneous. -/
private theorem IsGradedBy.map_coeff (h : IsGradedBy x γ) (a : S) (n : ℕ) :
    γ ((γ a).coeff n) = monomial n ((γ a).coeff n) := by
  have ha := h.coeff_mem a n
  generalize (γ a).coeff n = b at ha
  induction ha using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨w, rfl, rfl⟩ := hy; exact h.map_word w
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, map_add]
  | neg y _ hy => rw [map_neg, hy, map_neg]

private theorem IsGradedBy.eval_one (h : IsGradedBy x γ) (a : S) : (γ a).eval 1 = a := by
  have ha := h.gen a
  induction ha using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; rw [h.map_word, eval_monomial, one_pow, mul_one]
  | zero => rw [map_zero, eval_zero]
  | add y z _ _ hy hz => rw [map_add, eval_add, hy, hz]
  | neg y _ hy => rw [map_neg, eval_neg, hy]

/-- An element is the sum of its homogeneous components. -/
private theorem IsGradedBy.sum_coeff (h : IsGradedBy x γ) (a : S) :
    ∑ n ∈ range ((γ a).natDegree + 1), (γ a).coeff n = a := by
  have := h.eval_one a
  rw [eval_eq_sum_range] at this
  simpa only [one_pow, mul_one] using this

variable (γ) in
/-- The elements without components of degree less than `m`. -/
private def level (m : ℕ) : AddSubgroup S where
  carrier := {a | ∀ n < m, (γ a).coeff n = 0}
  add_mem' ha hb n hn := by rw [map_add, coeff_add, ha n hn, hb n hn, add_zero]
  zero_mem' n _ := by rw [map_zero, coeff_zero]
  neg_mem' ha n hn := by rw [map_neg, coeff_neg, ha n hn, neg_zero]

private theorem mem_level_zero (a : S) : a ∈ level γ 0 := fun _ hn ↦ absurd hn (Nat.not_lt_zero _)

private theorem mul_mem_level {m n : ℕ} {a b : S} (ha : a ∈ level γ m) (hb : b ∈ level γ n) :
    a * b ∈ level γ (m + n) := fun k hk ↦ by
  rw [map_mul, coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  by_cases h : p.1 < m
  · rw [ha _ h, zero_mul]
  · rw [hb _ (by lia), mul_zero]

private theorem mul_left_mem_level {m : ℕ} (a : S) {b : S} (hb : b ∈ level γ m) :
    a * b ∈ level γ m := by
  simpa only [zero_add] using mul_mem_level (mem_level_zero a) hb

private theorem mul_right_mem_level {m : ℕ} {a : S} (ha : a ∈ level γ m) (b : S) :
    a * b ∈ level γ m :=
  mul_mem_level ha (mem_level_zero b)

private theorem pow_mem_level {M : Matrix (Fin 3) (Fin 3) S} (hM : ∀ a b, M a b ∈ level γ 1)
    (N : ℕ) (a b : Fin 3) : (M ^ N) a b ∈ level γ N := by
  induction N generalizing a b with
  | zero => exact mem_level_zero _
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_mem fun p _ ↦ mul_mem_level (ih a p) (hM p b)

private theorem IsGradedBy.word_mem_level (h : IsGradedBy x γ) {m : ℕ} {w : List (Fin 3)}
    (hw : m ≤ w.length) : word x w ∈ level γ m := fun n hn ↦ by
  rw [h.map_word, coeff_monomial_of_ne _ (by lia)]

/-- An element without components of degree less than `m` is a sum of words of length at least
`m`. -/
private theorem IsGradedBy.mem_closure_words (h : IsGradedBy x γ) {m : ℕ} {a : S}
    (ha : a ∈ level γ m) :
    a ∈ AddSubgroup.closure {y | ∃ w : List (Fin 3), m ≤ w.length ∧ y = word x w} := by
  rw [← h.sum_coeff a]
  refine sum_mem fun n _ ↦ ?_
  by_cases hn : n < m
  · rw [ha n hn]; exact zero_mem _
  · refine AddSubgroup.closure_mono ?_ (h.coeff_mem a n)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, by lia, rfl⟩

variable (γ) in
/-- The additive group generated by the products `s * a * t` where `s` and `t` have no components
of degree less than `c`. -/
private def sandwich (c : ℕ) (a : S) : AddSubgroup S :=
  AddSubgroup.closure {y | ∃ s ∈ level γ c, ∃ t ∈ level γ c, y = s * a * t}

/-- The additive group `sandwich γ c a` is a two-sided ideal. -/
private theorem mul_mem_sandwich {c : ℕ} {a z : S} (hz : z ∈ sandwich γ c a) (b b' : S) :
    b * z * b' ∈ sandwich γ c a := by
  rw [sandwich] at hz ⊢
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨b * s, mul_left_mem_level b hs, t * b',
      mul_right_mem_level ht b', by simp only [mul_assoc]⟩
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add z z' _ _ h h' => rw [mul_add, add_mul]; exact add_mem h h'
  | neg z _ h => rw [mul_neg, neg_mul]; exact neg_mem h

/-- The components of a product `s * y * t` with a homogeneous factor `y` are sums of products of
components of `s`, the factor `y` and components of `t`. -/
private theorem coeff_mul_mem {d n : ℕ} {s y t : S} (hy : γ y = monomial d y) {K : AddSubgroup S}
    (hK : ∀ i j, d + i + j = n → (γ s).coeff i * y * (γ t).coeff j ∈ K) :
    (γ (s * y * t)).coeff n ∈ K := by
  rw [map_mul, map_mul, hy, coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  rw [coeff_mul, sum_mul]
  refine sum_mem fun q hq ↦ ?_
  rw [mem_antidiagonal] at hp hq
  rw [coeff_monomial_apply]
  split_ifs with hdq
  · exact hK _ _ (by lia)
  · rw [mul_zero, zero_mul]; exact zero_mem _

/-- The ideal generated by a homogeneous element contains the components of its elements. -/
private theorem coeff_mem_sandwich {d : ℕ} {y z : S} (hy : γ y = monomial d y)
    (hz : z ∈ sandwich γ 0 y) (n : ℕ) : (γ z).coeff n ∈ sandwich γ 0 y := by
  rw [sandwich] at hz ⊢
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, -, t, -, rfl⟩ := hz
    exact coeff_mul_mem hy fun i j _ ↦
      AddSubgroup.subset_closure ⟨_, mem_level_zero _, _, mem_level_zero _, rfl⟩
  | zero => rw [map_zero, coeff_zero]; exact zero_mem _
  | add z z' _ _ h h' => rw [map_add, coeff_add]; exact add_mem h h'
  | neg z _ h => rw [map_neg, coeff_neg]; exact neg_mem h

end graded

/-! ### An infinite graded algebra whose matrices of positive degree are nilpotent -/

section count

/-- The homogeneous components of an element of the free algebra. -/
private noncomputable def grading : 𝔽₂⟨X⟩ →+* 𝔽₂⟨X⟩[X] :=
  (lift 𝔽₂ fun i ↦ monomial 1 (ι 𝔽₂ i) : 𝔽₂⟨X⟩ →ₐ[𝔽₂] 𝔽₂⟨X⟩[X]).toRingHom

private theorem isGradedBy_grading : IsGradedBy (ι 𝔽₂) grading where
  two := by
    have : algebraMap 𝔽₂ 𝔽₂⟨X⟩ 2 = 0 := by rw [show (2 : 𝔽₂) = 0 from rfl, map_zero]
    simpa only [map_ofNat] using this
  gen a := by
    -- sums of words are stable under multiplication by `a` from the left
    suffices h : ∀ b ∈ AddSubgroup.closure (Set.range (word (ι 𝔽₂))),
        a * b ∈ AddSubgroup.closure (Set.range (word (ι 𝔽₂))) by
      simpa only [mul_one] using h 1 (AddSubgroup.subset_closure ⟨[], by simp [word]⟩)
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro b hb
      obtain rfl | rfl : r = 0 ∨ r = 1 := by revert r; decide
      · rw [map_zero, zero_mul]; exact zero_mem _
      · rwa [map_one, one_mul]
    | grade1 i =>
      intro b hb
      induction hb using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact AddSubgroup.subset_closure ⟨i :: w, word_cons _ i w⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | mul a b ha hb => exact fun c hc ↦ by rw [mul_assoc]; exact ha _ (hb _ hc)
    | add a b ha hb => exact fun c hc ↦ by rw [add_mul]; exact add_mem (ha _ hc) (hb _ hc)
  letter i := lift_ι_apply _ _

/-- The shift by one letter. -/
private def shift (i : Fin 3) : Module.End 𝔽₂ WordFun := LinearMap.funLeft 𝔽₂ 𝔽₂ (i :: ·)

/-- The action of the free algebra on functions of words, each generator acting by a shift. -/
private noncomputable def shiftAct : 𝔽₂⟨X⟩ →ₐ[𝔽₂] Module.End 𝔽₂ WordFun := lift 𝔽₂ shift

/-- The functions supported on words of length `n`. -/
private def homog (n : ℕ) : Submodule 𝔽₂ WordFun := .pi {w | w.length ≠ n} fun _ ↦ ⊥

private theorem mem_homog {n : ℕ} {φ : WordFun} :
    φ ∈ homog n ↔ ∀ w, w.length ≠ n → φ w = 0 := Iff.rfl

private theorem finite_homog (n : ℕ) : Finite (homog n) := by
  have := (List.finite_length_eq (Fin 3) n).to_subtype
  refine Finite.of_injective
    (fun (φ : homog n) (w : {w : List (Fin 3) | w.length = n}) ↦ (φ : WordFun) w)
    fun φ ψ h ↦ Subtype.ext (funext fun w ↦ ?_)
  by_cases hw : w.length = n
  · exact congrFun h ⟨w, hw⟩
  · rw [mem_homog.1 φ.2 w hw, mem_homog.1 ψ.2 w hw]

private theorem shiftAct_word (u : List (Fin 3)) (φ : WordFun) (w : List (Fin 3)) :
    shiftAct (word (ι 𝔽₂) u) φ w = φ (u.reverse ++ w) := by
  induction u generalizing w with
  | nil => simp [word]
  | cons i u ih =>
    have h : shiftAct (ι 𝔽₂ i) = shift i := lift_ι_apply _ _
    rw [word_cons, map_mul, h, mul_apply_eq_comp]
    exact (ih (i :: w)).trans (by simp)

/-- A homogeneous element of degree `d` lowers the length of words by `d`. -/
private theorem shiftAct_coeff_apply (f : 𝔽₂⟨X⟩) {d n : ℕ} {φ : WordFun} (hφ : φ ∈ homog n)
    {w : List (Fin 3)} (hw : w.length + d ≠ n) : shiftAct ((grading f).coeff d) φ w = 0 := by
  have hf := isGradedBy_grading.coeff_mem f d
  generalize (grading f).coeff d = y at hf
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    rw [shiftAct_word]
    exact mem_homog.1 hφ _ (by simp only [List.length_append, List.length_reverse]; lia)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, Pi.add_apply, hy, hz, add_zero]
  | neg y _ hy => rw [map_neg, LinearMap.neg_apply, Pi.neg_apply, hy, neg_zero]

/-- The function that vanishes at the empty word and has given shifts. -/
private def glue : (Fin 3 → WordFun) →ₗ[𝔽₂] WordFun where
  toFun ψ
    | [] => 0
    | i :: w => ψ i w
  map_add' ψ ψ' := funext fun w ↦ by cases w <;> simp
  map_smul' c ψ := funext fun w ↦ by cases w <;> simp

private theorem shiftAct_word_glue (u : List (Fin 3)) (i : Fin 3) (ψ : Fin 3 → WordFun) :
    shiftAct (word (ι 𝔽₂) (u ++ [i])) (glue ψ) = shiftAct (word (ι 𝔽₂) u) (ψ i) := by
  funext w
  rw [shiftAct_word, shiftAct_word, List.reverse_append]
  rfl

private theorem glue_mem_homog {n : ℕ} {ψ : Fin 3 → WordFun} (h : ∀ i, ψ i ∈ homog n) :
    glue ψ ∈ homog (n + 1) := by
  refine mem_homog.2 fun w hw ↦ ?_
  cases w with
  | nil => rfl
  | cons i w => exact mem_homog.1 (h i) w fun h0 ↦ hw (by rw [List.length_cons, h0])

variable (e : ℕ → Matrix (Fin 3) (Fin 3) 𝔽₂⟨X⟩)

/-- The homogeneous relations: the components of the entries of the powers `e i ^ (i + 7)`. -/
private noncomputable def relation (i : ℕ) (a b : Fin 3) (d : ℕ) : 𝔽₂⟨X⟩ :=
  (grading ((e i ^ (i + 7)) a b)).coeff d

/-- The functions killed by the two-sided ideal generated by the relations. -/
private noncomputable def killed : Submodule 𝔽₂ WordFun :=
  ⨅ (i) (a) (b) (d) (g), LinearMap.ker (shiftAct (relation e i a b d * g))

variable {e} in
private theorem mem_killed {φ : WordFun} : φ ∈ killed e ↔
    ∀ i a b d g, shiftAct (relation e i a b d) (shiftAct g φ) = 0 := by
  simp only [killed, Submodule.mem_iInf, LinearMap.mem_ker, map_mul, mul_apply_eq_comp]

private theorem shiftAct_mem_killed {φ : WordFun} (h : φ ∈ killed e) (f : 𝔽₂⟨X⟩) :
    shiftAct f φ ∈ killed e := mem_killed.2 fun i a b d g ↦ by
  have := mem_killed.1 h i a b d (g * f)
  rwa [map_mul, mul_apply_eq_comp] at this

private theorem shiftAct_glue_mem {ψ : Fin 3 → WordFun} (h : ∀ i, ψ i ∈ killed e) {f : 𝔽₂⟨X⟩}
    (hf : f ∈ level grading 1) : shiftAct f (glue ψ) ∈ killed e := by
  have hf' := isGradedBy_grading.mem_closure_words hf
  clear hf
  induction hf' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    obtain rfl | ⟨u, i, rfl⟩ := u.eq_nil_or_concat'
    · simp at hu
    · rw [shiftAct_word_glue]
      exact shiftAct_mem_killed e (h i) _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

private theorem glue_mem_killed {ψ : Fin 3 → WordFun} (h : ∀ i, ψ i ∈ killed e)
    (h0 : ∀ i a b d, shiftAct (relation e i a b d) (glue ψ) = 0) : glue ψ ∈ killed e := by
  refine mem_killed.2 fun i a b d g ↦ ?_
  have hg := isGradedBy_grading.gen g
  induction hg using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    obtain rfl | ⟨u, j, rfl⟩ := u.eq_nil_or_concat'
    · simpa [word] using h0 i a b d
    · rw [shiftAct_word_glue]
      exact mem_killed.1 (h j) i a b d _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, map_add, hy, hz, add_zero]
  | neg y _ hy => rw [map_neg, LinearMap.neg_apply, map_neg, hy, neg_zero]

/-- The dimension of the space of killed functions supported on words of length `n`. -/
private noncomputable def killedDim (n : ℕ) : ℕ :=
  Module.finrank 𝔽₂ (killed e ⊓ homog n : Submodule 𝔽₂ WordFun)

private theorem finite_killed (n : ℕ) : Finite (killed e ⊓ homog n : Submodule 𝔽₂ WordFun) :=
  have := finite_homog n
  Finite.of_injective _ (Submodule.inclusion_injective (inf_le_right : killed e ⊓ homog n ≤ _))

section
variable {e} (he : ∀ i a b, (grading (e i a b)).coeff 0 = 0)
include he

private theorem relation_eq_zero {i d : ℕ} (hd : d < i + 7) (a b : Fin 3) :
    relation e i a b d = 0 :=
  pow_mem_level (fun a b n hn ↦ by rw [Nat.lt_one_iff.1 hn]; exact he i a b) (i + 7) a b d hd

private theorem relation_mem_level (i : ℕ) (a b : Fin 3) (d : ℕ) :
    relation e i a b d ∈ level grading 1 := by
  intro n hn
  by_cases hd : d < i + 7
  · rw [relation_eq_zero he hd, map_zero, coeff_zero]
  · rw [relation, isGradedBy_grading.map_coeff, coeff_monomial_of_ne _ (by lia)]

/-- **The Golod–Shafarevich inequality** for the relations `relation e i a b d`. -/
private theorem killedDim_recursion (n : ℕ) :
    3 * killedDim e n ≤ killedDim e (n + 1) +
      ∑ i ∈ range (n - 5), ∑ j ∈ range (n - 5 - i), 9 * killedDim e (n - 6 - i - j) := by
  let V (m : ℕ) : Submodule 𝔽₂ WordFun := killed e ⊓ homog m
  have hV (m : ℕ) : Finite (V m) := finite_killed e m
  let inc : (Fin 3 → V n) →ₗ[𝔽₂] (Fin 3 → WordFun) := .pi fun k ↦ (V n).subtype ∘ₗ .proj k
  have h1 (p : Fin 3 → V n) (k : Fin 3) : inc p k ∈ killed e := (p k).2.1
  have h2 (p : Fin 3 → V n) (k : Fin 3) : inc p k ∈ homog n := (p k).2.2
  -- `L` applies the relations of degree at most `n + 1` to the function with given shifts
  let L : (Fin 3 → V n) →ₗ[𝔽₂] ((i : Fin (n - 5)) → (j : Fin (n - 5 - i)) → Fin 3 → Fin 3 →
      V (n - 6 - i - j)) :=
    .pi fun i ↦ .pi fun j ↦ .pi fun a ↦ .pi fun b ↦
      .codRestrict _ (shiftAct (relation e i a b (i + j + 7)) ∘ₗ glue ∘ₗ inc) fun p ↦
        ⟨shiftAct_glue_mem e (h1 p) (relation_mem_level he _ _ _ _), mem_homog.2 fun w hw ↦
          shiftAct_coeff_apply _ (glue_mem_homog (h2 p)) (by lia)⟩
  -- on the kernel of `L` this function is killed, since the other relations vanish on it anyway
  let G : LinearMap.ker L →ₗ[𝔽₂] V (n + 1) :=
    .codRestrict _ (glue ∘ₗ inc ∘ₗ (LinearMap.ker L).subtype) fun p ↦ by
      refine ⟨glue_mem_killed e (h1 p) fun i a b d ↦ ?_, glue_mem_homog (h2 p)⟩
      by_cases hd : d < i + 7
      · rw [relation_eq_zero he hd, map_zero, LinearMap.zero_apply]
      by_cases hd' : n + 1 < d
      · exact funext fun w ↦ shiftAct_coeff_apply _ (glue_mem_homog (h2 p)) (by lia)
      obtain ⟨j, rfl⟩ : ∃ j, d = i + j + 7 := ⟨d - i - 7, by lia⟩
      have h := congrFun (congrFun (LinearMap.mem_ker.1 p.2) ⟨i, by lia⟩) ⟨j, by lia⟩
      exact congrArg Subtype.val (congrFun (congrFun h a) b)
  have hG : Function.Injective G := fun p q hpq ↦ by
    refine Subtype.ext (funext fun k ↦ Subtype.ext (funext fun w ↦ ?_))
    exact congrFun (congrArg Subtype.val hpq) (k :: w)
  have h3 := LinearMap.finrank_le_finrank_of_injective hG
  have h4 := LinearMap.finrank_range_add_finrank_ker L
  have h5 := Submodule.finrank_le (LinearMap.range L)
  have h6 : Module.finrank 𝔽₂ ((i : Fin (n - 5)) → (j : Fin (n - 5 - i)) → Fin 3 → Fin 3 →
      V (n - 6 - i - j)) =
      ∑ i ∈ range (n - 5), ∑ j ∈ range (n - 5 - i), 9 * killedDim e (n - 6 - i - j) := by
    rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range fun i ↦
      ∑ j ∈ range (n - 5 - i), 9 * killedDim e (n - 6 - i - j)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range fun j ↦
      9 * killedDim e (n - 6 - i - j)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Module.finrank_pi_fintype, sum_const, Module.finrank_pi_fintype, sum_const, smul_smul]
    rfl
  have h7 : Module.finrank 𝔽₂ (Fin 3 → V n) = 3 * killedDim e n := by
    rw [Module.finrank_pi_fintype, sum_const]
    rfl
  rw [h6] at h5
  rw [h7] at h4
  change _ ≤ killedDim e (n + 1) at h3
  lia

/-- The function supported on the empty word is killed. -/
private theorem one_le_killedDim_zero : 1 ≤ killedDim e 0 := by
  have := finite_killed e 0
  refine Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2
    ⟨fun w ↦ if w = [] then 1 else 0, ⟨mem_killed.2 fun i a b d g ↦ ?_,
      mem_homog.2 fun w hw ↦ ?_⟩, fun h ↦ ?_⟩)
  · have h : shiftAct g (fun w ↦ if w = [] then 1 else 0) ∈ homog 0 := by
      refine mem_homog.2 fun w hw ↦ ?_
      have hg := isGradedBy_grading.gen g
      induction hg using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨u, rfl⟩ := hy
        rw [shiftAct_word]
        exact ite_eq_right fun h ↦ hw (by rw [(List.append_eq_nil_iff.1 h).2]; rfl)
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, Pi.add_apply, hy, hz, add_zero]
      | neg y _ hy => rw [map_neg, LinearMap.neg_apply, Pi.neg_apply, hy, neg_zero]
    by_cases hd : d < i + 7
    · rw [relation_eq_zero he hd, map_zero, LinearMap.zero_apply]
    · exact funext fun w ↦ shiftAct_coeff_apply _ h (by lia)
  · exact ite_eq_right fun h ↦ hw (by rw [h]; rfl)
  · exact one_ne_zero ((ite_eq_left rfl).symm.trans (congrFun h []))

end

/-- A sequence with this recursion at least doubles at every step, so it remains positive. -/
private theorem one_le_of_recursion (a : ℕ → ℕ) (h0 : 1 ≤ a 0)
    (h : ∀ n, 3 * a n ≤ a (n + 1) +
      ∑ i ∈ range (n - 5), ∑ j ∈ range (n - 5 - i), 9 * a (n - 6 - i - j)) (n : ℕ) :
    1 ≤ a n := by
  have key : ∀ n, 2 * a n ≤ a (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : ∀ m ≤ n, ∑ j ∈ range (m + 1), a (m - j) ≤ 2 * a m := by
        intro m hm
        induction m with
        | zero => simp only [zero_add, sum_range_one, Nat.sub_zero]; lia
        | succ m ihm =>
          rw [sum_range_succ']
          simp only [Nat.add_sub_add_right, Nat.sub_zero]
          have := ihm (by lia)
          have := ih m (by lia)
          lia
      have h2 : ∀ m ≤ n,
          ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1 - i), a (m - i - j) ≤ 4 * a m := by
        intro m hm
        induction m with
        | zero => simp only [zero_add, sum_range_one, Nat.sub_zero]; lia
        | succ m ihm =>
          rw [sum_range_succ']
          simp only [Nat.add_sub_add_right, Nat.sub_zero]
          have := ihm (by lia)
          have := ih m (by lia)
          have := h1 (m + 1) hm
          lia
      have h3 := h n
      by_cases hn : n < 6
      · rw [show n - 5 = 0 by lia, range_zero, sum_empty] at h3
        lia
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by lia⟩
        have h4 := h2 m (by lia)
        simp only [← mul_sum, show m + 6 - 5 = m + 1 by lia, Nat.add_sub_cancel] at h3
        have := ih m (by lia)
        have := ih (m + 1) (by lia)
        have := ih (m + 2) (by lia)
        have := ih (m + 3) (by lia)
        have := ih (m + 4) (by lia)
        have := ih (m + 5) (by lia)
        lia
  induction n with
  | zero => exact h0
  | succ n ih => have := key n; lia

/-- The elements all of whose homogeneous components kill `killed e`. -/
private noncomputable def nilIdeal : Ideal 𝔽₂⟨X⟩ where
  carrier := {f | ∀ d, ∀ φ ∈ killed e, shiftAct ((grading f).coeff d) φ = 0}
  add_mem' h h' d φ hφ := by
    rw [map_add, coeff_add, map_add, LinearMap.add_apply, h d φ hφ, h' d φ hφ, add_zero]
  zero_mem' d φ _ := by rw [map_zero, coeff_zero, map_zero, LinearMap.zero_apply]
  smul_mem' c f h d φ hφ := by
    rw [smul_eq_mul, map_mul, coeff_mul, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun p _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, h p.2 φ hφ, map_zero]

/-- A two-sided ideal that contains the homogeneous components of its elements. -/
private structure IsGradedIdeal (J : Ideal 𝔽₂⟨X⟩) : Prop where
  twoSided : J.IsTwoSided
  coeff_mem : ∀ f ∈ J, ∀ n, (grading f).coeff n ∈ J

private theorem isGradedIdeal_nilIdeal : IsGradedIdeal (nilIdeal e) where
  twoSided := ⟨fun c hf d φ hφ ↦ by
    rw [map_mul, coeff_mul, map_sum, LinearMap.sum_apply]
    refine sum_eq_zero fun p _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp]
    exact hf p.1 _ (shiftAct_mem_killed e hφ _)⟩
  coeff_mem f hf n d φ hφ := by
    rw [isGradedBy_grading.map_coeff, coeff_monomial_apply]
    split_ifs with h
    · exact hf n φ hφ
    · rw [map_zero, LinearMap.zero_apply]

/-- **Infinite dimension:** the quotient by `nilIdeal e` is nonzero in every degree. -/
private theorem exists_word_notMem_nilIdeal (he : ∀ i a b, (grading (e i a b)).coeff 0 = 0)
    (n : ℕ) : ∃ w : List (Fin 3), w.length = n ∧ word (ι 𝔽₂) w ∉ nilIdeal e := by
  have hn : 1 ≤ killedDim e n :=
    one_le_of_recursion (killedDim e) (one_le_killedDim_zero he) (killedDim_recursion he) n
  have := finite_killed e n
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 (Submodule.one_le_finrank_iff.1 hn)
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  have hl : w.length = n := by
    by_contra h
    exact hw (mem_homog.1 hφ.2 w h)
  refine ⟨w.reverse, by rw [List.length_reverse, hl], fun h ↦ hw ?_⟩
  have h1 := congrFun (h n φ hφ.1) []
  rw [isGradedBy_grading.map_word, List.length_reverse, hl, coeff_monomial_same,
    shiftAct_word] at h1
  simpa using h1

/-- **Nil matrices:** the entries of a power of each matrix `e i` lie in `nilIdeal e`. -/
private theorem pow_mem_nilIdeal (i : ℕ) (a b : Fin 3) : (e i ^ (i + 7)) a b ∈ nilIdeal e :=
  fun d φ hφ ↦ by simpa [relation] using mem_killed.1 hφ i a b d 1

/-- There is a graded ideal of infinite codimension modulo which every `3 × 3` matrix with entries
of positive degree is nilpotent. -/
private theorem exists_nil_ideal : ∃ J : Ideal 𝔽₂⟨X⟩, IsGradedIdeal J ∧
    (∀ n, ∃ w : List (Fin 3), w.length = n ∧ word (ι 𝔽₂) w ∉ J) ∧
    ∀ M : Matrix (Fin 3) (Fin 3) 𝔽₂⟨X⟩, (∀ a b, (grading (M a b)).coeff 0 = 0) →
      ∃ N : ℕ, ∀ a b, (M ^ N) a b ∈ J := by
  have : Countable 𝔽₂⟨X⟩ := FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective.countable
  have : Countable (Matrix (Fin 3) (Fin 3) 𝔽₂⟨X⟩) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → 𝔽₂⟨X⟩))
  obtain ⟨e, he⟩ := (Set.to_countable
    {M : Matrix (Fin 3) (Fin 3) 𝔽₂⟨X⟩ | ∀ a b, (grading (M a b)).coeff 0 = 0}).exists_eq_range
      ⟨0, by simp⟩
  have he' : ∀ i a b, (grading (e i a b)).coeff 0 = 0 := fun i ↦ he.ge ⟨i, rfl⟩
  refine ⟨nilIdeal e, isGradedIdeal_nilIdeal e, exists_word_notMem_nilIdeal e he', fun M hM ↦ ?_⟩
  obtain ⟨i, rfl⟩ := he.le hM
  exact ⟨i + 7, pow_mem_nilIdeal e i⟩

end count

/-! ### Passing to a quotient in which every nonzero ideal has finite codimension -/

section maximal

/-- A graded ideal that misses a word of every length lies in one that is maximal with this
property: each larger graded ideal contains all words of some length. -/
private theorem exists_maximal_ideal {J₀ : Ideal 𝔽₂⟨X⟩} (h₀ : IsGradedIdeal J₀)
    (h : ∀ n, ∃ w : List (Fin 3), w.length = n ∧ word (ι 𝔽₂) w ∉ J₀) :
    ∃ J, J₀ ≤ J ∧ IsGradedIdeal J ∧
      (∀ n, ∃ w : List (Fin 3), w.length = n ∧ word (ι 𝔽₂) w ∉ J) ∧
      ∀ J', IsGradedIdeal J' → J < J' →
        ∃ n, ∀ w : List (Fin 3), w.length = n → word (ι 𝔽₂) w ∈ J' := by
  let T : Set (Ideal 𝔽₂⟨X⟩) := {J | IsGradedIdeal J ∧
    ∀ n, ∃ w : List (Fin 3), w.length = n ∧ word (ι 𝔽₂) w ∉ J}
  have hT : ∀ c ⊆ T, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ T, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain J₁ hJ₁
    have hmem : ∀ {f}, f ∈ sSup c ↔ ∃ J ∈ c, f ∈ J :=
      Submodule.mem_sSup_of_directed ⟨J₁, hJ₁⟩ hchain.directedOn
    refine ⟨sSup c, ⟨⟨⟨fun b ha ↦ ?_⟩, fun f hf n ↦ ?_⟩, fun n ↦ ?_⟩, fun J hJ ↦ le_sSup hJ⟩
    · obtain ⟨J, hJ, ha⟩ := hmem.1 ha
      exact hmem.2 ⟨J, hJ, (hc hJ).1.twoSided.mul_mem_of_left b ha⟩
    · obtain ⟨J, hJ, hf⟩ := hmem.1 hf
      exact hmem.2 ⟨J, hJ, (hc hJ).1.coeff_mem f hf n⟩
    · -- the finitely many words of length `n` would all lie in one ideal of the chain
      by_contra! hcon
      have hfin := (List.finite_length_eq (Fin 3) n).image (word (ι 𝔽₂))
      obtain ⟨J, hJ, hsub⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
        (f := fun J : Ideal 𝔽₂⟨X⟩ ↦ (J : Set 𝔽₂⟨X⟩)) (s := hfin.toFinset) ⟨J₁, hJ₁⟩
        hchain.directedOn (by
          rw [Set.Finite.coe_toFinset]
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨J, hJ, h⟩ := hmem.1 (hcon w hw)
          exact Set.mem_iUnion₂.2 ⟨J, hJ, h⟩)
      obtain ⟨w, hw, hwJ⟩ := (hc hJ).2 n
      exact hwJ (hsub (hfin.mem_toFinset.2 ⟨w, hw, rfl⟩))
  obtain ⟨J, hJ, hmax⟩ := zorn_le_nonempty₀ T hT J₀ ⟨h₀, h⟩
  refine ⟨J, hJ, hmax.prop.1, hmax.prop.2, fun J' hJ' hlt ↦ ?_⟩
  by_contra! hcon
  exact hlt.not_ge (hmax.le_of_ge ⟨hJ', hcon⟩ hlt.le)

/-- The properties of the graded ring from which the group is built: it is infinite, a nonzero
homogeneous element generates an ideal containing all words of some length, and `3 × 3` matrices
with entries of positive degree are nilpotent. -/
private structure IsNilJustInfinite {S : Type*} [Ring S] (x : Fin 3 → S) (γ : S →+* S[X]) : Prop
    extends IsGradedBy x γ where
  exists_word_ne_zero : ∀ n, ∃ w : List (Fin 3), w.length = n ∧ word x w ≠ 0
  word_mem : ∀ {d : ℕ} {y : S}, γ y = monomial d y → y ≠ 0 →
    ∃ m, ∀ w : List (Fin 3), w.length = m → word x w ∈ sandwich γ 0 y
  nil : ∀ M : Matrix (Fin 3) (Fin 3) S, (∀ a b, (γ (M a b)).coeff 0 = 0) → IsNilpotent M

/-- Such a ring exists: the quotient of the free algebra by a graded ideal that is maximal among
those that miss a word of every length. -/
private theorem exists_isNilJustInfinite : ∃ (S : Type) (_ : Ring S) (x : Fin 3 → S)
    (γ : S →+* S[X]), IsNilJustInfinite x γ := by
  obtain ⟨J₀, h₀, hinf₀, hnil⟩ := exists_nil_ideal
  obtain ⟨J, hle, hJ, hinf, hmax⟩ := exists_maximal_ideal h₀ hinf₀
  have := hJ.twoSided
  let π : 𝔽₂⟨X⟩ →+* 𝔽₂⟨X⟩ ⧸ J := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 {f} : π f = 0 ↔ f ∈ J := Ideal.Quotient.eq_zero_iff_mem
  let x (i : Fin 3) : 𝔽₂⟨X⟩ ⧸ J := π (ι 𝔽₂ i)
  have hw (w : List (Fin 3)) : π (word (ι 𝔽₂) w) = word x w := by
    rw [word, map_list_prod, List.map_map]
    rfl
  let γ : (𝔽₂⟨X⟩ ⧸ J) →+* (𝔽₂⟨X⟩ ⧸ J)[X] :=
    Ideal.Quotient.lift J ((Polynomial.mapRingHom π).comp grading) fun f hf ↦ by
      ext n
      rw [RingHom.comp_apply, coe_mapRingHom, coeff_map, coeff_zero]
      exact hπ0.2 (hJ.coeff_mem f hf n)
  have hγ (f) : γ (π f) = (grading f).map π := rfl
  have hγc (f n) : (γ (π f)).coeff n = π ((grading f).coeff n) := by rw [hγ, coeff_map]
  refine ⟨𝔽₂⟨X⟩ ⧸ J, inferInstance, x, γ, ⟨⟨?_, fun a ↦ ?_, fun i ↦ ?_⟩, fun n ↦ ?_,
    fun {d y} hy hy0 ↦ ?_, fun M hM ↦ ?_⟩⟩
  · have := congrArg π isGradedBy_grading.two
    rwa [map_ofNat, map_zero] at this
  · obtain ⟨f, rfl⟩ := hπ a
    have hf := isGradedBy_grading.gen f
    induction hf using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨w, (hw w).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  · change γ (π _) = _
    rw [hγ, isGradedBy_grading.letter, map_monomial]
  · obtain ⟨w, hn, hwJ⟩ := hinf n
    exact ⟨w, hn, fun h ↦ hwJ (hπ0.1 ((hw w).trans h))⟩
  · -- the preimage of the ideal generated by `y` is a graded ideal larger than `J`
    obtain ⟨g, rfl⟩ := hπ y
    let J' : Ideal 𝔽₂⟨X⟩ :=
      { (sandwich γ 0 (π g)).comap π.toAddMonoidHom with
        smul_mem' := fun c f h ↦ by
          change π (c * f) ∈ sandwich γ 0 (π g)
          rw [map_mul, ← mul_one (π c * π f)]
          exact mul_mem_sandwich h _ _ }
    have hJ' : IsGradedIdeal J' := by
      refine ⟨⟨fun {f} c h ↦ ?_⟩, fun f h n ↦ ?_⟩
      · change π (f * c) ∈ sandwich γ 0 (π g)
        rw [map_mul, ← one_mul (π f)]
        exact mul_mem_sandwich h _ _
      · change π ((grading f).coeff n) ∈ sandwich γ 0 (π g)
        rw [← hγc]
        exact coeff_mem_sandwich hy h n
    have hg : g ∈ J' := by
      change π g ∈ sandwich γ 0 (π g)
      exact AddSubgroup.subset_closure
        ⟨1, mem_level_zero 1, 1, mem_level_zero 1, by rw [one_mul, mul_one]⟩
    have hle' : J ≤ J' := fun f hf ↦ by
      change π f ∈ sandwich γ 0 (π g)
      rw [hπ0.2 hf]
      exact zero_mem _
    obtain ⟨m, hm⟩ := hmax J' hJ' (lt_of_le_of_ne hle' fun h ↦ hy0 (hπ0.2 (h ▸ hg)))
    exact ⟨m, fun w hwm ↦ hw w ▸ hm w hwm⟩
  · -- a matrix lifts to one with entries of positive degree
    choose f hf using fun a b ↦ hπ (M a b)
    let M' : Matrix (Fin 3) (Fin 3) 𝔽₂⟨X⟩ := fun a b ↦ f a b - (grading (f a b)).coeff 0
    have hM' : π.mapMatrix M' = M := by
      ext a b
      change π (f a b - _) = _
      rw [map_sub, ← hγc, hf, hM, sub_zero]
    obtain ⟨N, hN⟩ := hnil M' fun a b ↦ by
      change (grading (f a b - _)).coeff 0 = 0
      rw [map_sub, coeff_sub, isGradedBy_grading.map_coeff, coeff_monomial_same, sub_self]
    refine ⟨N, ?_⟩
    rw [← hM', ← map_pow]
    ext a b
    exact hπ0.2 (hle (hN a b))

end maximal

/-! ### Ideals of finite codimension -/

section codimension

variable {S : Type*} [Ring S] {x : Fin 3 → S} {γ : S →+* S[X]}

variable (γ) in
/-- The components of degree `n` of the elements of `P` without components of higher degree. -/
private def topPart (P : AddSubgroup S) (n : ℕ) : AddSubgroup S where
  carrier := {b | ∃ z ∈ P, (∀ k, n < k → (γ z).coeff k = 0) ∧ (γ z).coeff n = b}
  add_mem' := by
    rintro _ _ ⟨z, hz, h, rfl⟩ ⟨z', hz', h', rfl⟩
    exact ⟨z + z', add_mem hz hz', fun k hk ↦ by
      rw [map_add, coeff_add, h k hk, h' k hk, add_zero], by rw [map_add, coeff_add]⟩
  zero_mem' :=
    ⟨0, zero_mem _, fun k _ ↦ by rw [map_zero, coeff_zero], by rw [map_zero, coeff_zero]⟩
  neg_mem' := by
    rintro _ ⟨z, hz, h, rfl⟩
    exact ⟨-z, neg_mem hz, fun k hk ↦ by rw [map_neg, coeff_neg, h k hk, neg_zero], by
      rw [map_neg, coeff_neg]⟩

/-- If all long words are top components of elements of `P`, then every element is a sum of short
words modulo `P`. -/
private theorem IsGradedBy.mem_sup_of_topPart (h : IsGradedBy x γ) {P : AddSubgroup S} {n₀ : ℕ}
    (hP : ∀ w : List (Fin 3), n₀ ≤ w.length → word x w ∈ topPart γ P w.length) (b : S) :
    b ∈ P ⊔ AddSubgroup.closure {y | ∃ w : List (Fin 3), w.length < n₀ ∧ y = word x w} := by
  suffices H : ∀ n, ∀ b : S, (∀ k, n ≤ k → (γ b).coeff k = 0) → b ∈ P ⊔
      AddSubgroup.closure {y | ∃ w : List (Fin 3), w.length < n₀ ∧ y = word x w} from
    H ((γ b).natDegree + 1) b fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by lia)
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [← h.sum_coeff b, sum_eq_zero fun k _ ↦ hb k k.zero_le]
    exact zero_mem _
  | succ n ih =>
    intro b hb
    by_cases hn : n < n₀
    · refine AddSubgroup.mem_sup_right ?_
      rw [← h.sum_coeff b]
      refine sum_mem fun k _ ↦ ?_
      by_cases hk : n + 1 ≤ k
      · rw [hb k hk]; exact zero_mem _
      · refine AddSubgroup.closure_mono ?_ (h.coeff_mem b k)
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w, by lia, rfl⟩
    · -- subtract an element of `P` with the same component of degree `n`
      have h1 : (γ b).coeff n ∈ topPart γ P n := by
        refine (AddSubgroup.closure_le _).2 ?_ (h.coeff_mem b n)
        rintro _ ⟨w, rfl, rfl⟩
        exact hP w (by lia)
      obtain ⟨z, hz, hz1, hz2⟩ := h1
      have h2 := ih (b - z) fun k hk ↦ by
        rw [map_sub, coeff_sub]
        obtain rfl | hk := hk.eq_or_lt
        · rw [hz2, sub_self]
        · rw [hb k hk, hz1 k hk, sub_zero]
      rw [← sub_add_cancel b z]
      exact add_mem h2 (AddSubgroup.mem_sup_left hz)

/-- Elements without a component of degree zero are nilpotent. -/
private theorem IsNilJustInfinite.isNilpotent (h : IsNilJustInfinite x γ) {b : S}
    (hb : b ∈ level γ 1) : IsNilpotent b := by
  obtain ⟨N, hN⟩ := h.nil (Matrix.diagonal fun _ ↦ b) fun i j ↦ by
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hb 0 one_pos
    · rw [map_zero γ, coeff_zero]
  rw [Matrix.diagonal_pow] at hN
  exact ⟨N, by simpa using congrFun (congrFun hN 0) 0⟩

/-- An ideal modulo which every element is a sum of short words contains all elements without
components of small degree: the quotient is finite, so its nil ideal of positive degree is
nilpotent. -/
private theorem IsNilJustInfinite.exists_level_le (h : IsNilJustInfinite x γ) (K : Ideal S)
    [K.IsTwoSided] {n₀ : ℕ} (hK : ∀ b : S, b ∈ K.toAddSubgroup ⊔
      AddSubgroup.closure {y | ∃ w : List (Fin 3), w.length < n₀ ∧ y = word x w}) :
    ∃ m, level γ m ≤ K.toAddSubgroup := by
  let π : S →+* S ⧸ K := Ideal.Quotient.mk K
  have hfg : AddGroup.FG (S ⧸ K) := by
    refine AddGroup.fg_iff.2 ⟨(fun w ↦ π (word x w)) '' {w : List (Fin 3) | w.length < n₀},
      eq_top_iff.2 fun q hq ↦ ?_, (List.finite_length_lt (Fin 3) n₀).image _⟩
    clear hq
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (hK b)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_add]
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨w, hw, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | neg z _ h1 => rw [map_neg]; exact neg_mem h1
  have h2 : (2 : S ⧸ K) = 0 := by
    have := congrArg π h.two
    rwa [map_ofNat, map_zero] at this
  have hfin : Finite (S ⧸ K) := AddCommGroup.finite_of_fg_isAddTorsion _ fun q ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, by rw [two_nsmul, ← two_mul, h2, zero_mul]⟩
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson (S ⧸ K)
  have hx : ∀ i, π (x i) ∈ Ring.jacobson (S ⧸ K) := by
    intro i
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : b * x i ∈ level γ 1 := mul_left_mem_level b fun n hn ↦ by
      rw [h.letter, coeff_monomial_of_ne _ (by lia)]
    obtain ⟨u, hu⟩ := ((h.isNilpotent h1).map π).isUnit_one_add
    refine ⟨(u⁻¹ : (S ⧸ K)ˣ), ?_⟩
    have h3 : ((u⁻¹ : (S ⧸ K)ˣ) : S ⧸ K) * (1 + π (b * x i)) = 1 := by rw [← hu, Units.inv_mul]
    rw [Submodule.mem_bot, sub_eq_zero, ← h3, mul_add, mul_one, map_mul, mul_assoc, add_comm]
  have hw : ∀ w : List (Fin 3), π (word x w) ∈ Ring.jacobson (S ⧸ K) ^ w.length := by
    intro w
    induction w with
    | nil => rw [List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | cons i w ih =>
      rw [word_cons, map_mul, List.length_cons, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (hx i) ih
  refine ⟨m, fun b hb ↦ (AddSubgroup.closure_le _).2 ?_ (h.mem_closure_words hb)⟩
  rintro _ ⟨w, hmw, rfl⟩
  have h1 := Ideal.pow_le_pow_right hmw (hw w)
  rw [hm] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- All long words are top components of elements of the ideal `sandwich γ c a`, for `a ≠ 0`. -/
private theorem IsNilJustInfinite.exists_word_mem_topPart (h : IsNilJustInfinite x γ) {a : S}
    (ha : a ≠ 0) (c : ℕ) : ∃ n₀, ∀ w : List (Fin 3), n₀ ≤ w.length →
      word x w ∈ topPart γ (sandwich γ c a) w.length := by
  -- the top component `y` of `a` is homogeneous, so the ideal it generates contains long words
  obtain ⟨d, hd⟩ : ∃ d, d = (γ a).natDegree := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (γ a).coeff d := ⟨_, rfl⟩
  have hy' : γ y = monomial d y := hy ▸ h.map_coeff a d
  have hy0 : y ≠ 0 := by
    rw [hy, hd]
    exact leadingCoeff_ne_zero.2 fun h0 ↦ ha (by rw [← h.eval_one a, h0, eval_zero])
  obtain ⟨m, hm⟩ := h.word_mem hy' hy0
  -- for homogeneous `s` and `t` the product `s * y * t` is the top component of `s * a * t`
  have hU : ∀ s ∈ level γ c, ∀ t ∈ level γ c, ∀ n,
      (γ (s * y * t)).coeff n ∈ topPart γ (sandwich γ c a) n := by
    intro s hs t ht n
    refine coeff_mul_mem hy' fun i j hij ↦ ?_
    by_cases hi : i < c
    · rw [hs _ hi, zero_mul, zero_mul]; exact zero_mem _
    by_cases hj : j < c
    · rw [ht _ hj, mul_zero]; exact zero_mem _
    refine ⟨(γ s).coeff i * a * (γ t).coeff j, AddSubgroup.subset_closure
      ⟨_, fun k hk ↦ ?_, _, fun k hk ↦ ?_, rfl⟩, fun k hk ↦ ?_, ?_⟩
    · rw [h.map_coeff, coeff_monomial_of_ne _ (by lia)]
    · rw [h.map_coeff, coeff_monomial_of_ne _ (by lia)]
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + i + j := ⟨k - i - j, by lia⟩
      rw [map_mul, map_mul, h.map_coeff, h.map_coeff, coeff_mul_monomial, coeff_monomial_mul,
        coeff_eq_zero_of_natDegree_lt (p := γ a) (by lia), mul_zero, zero_mul]
    · rw [map_mul, map_mul, h.map_coeff, h.map_coeff, ← hij, coeff_mul_monomial,
        coeff_monomial_mul, hy]
  refine ⟨m + 2 * c, fun w hw ↦ ?_⟩
  -- the middle part, of length `m`, of the word lies in the ideal generated by `y`
  have e : word x (w.take c) * word x ((w.drop c).take m) * word x ((w.drop c).drop m) =
      word x w := by
    rw [← word_append, ← word_append, List.append_assoc, List.take_append_drop,
      List.take_append_drop]
  have hl : word x (w.take c) ∈ level γ c := h.word_mem_level (by rw [List.length_take]; lia)
  have hr : word x ((w.drop c).drop m) ∈ level γ c :=
    h.word_mem_level (by rw [List.length_drop, List.length_drop]; lia)
  have h1 := hm ((w.drop c).take m) (by rw [List.length_take, List.length_drop]; lia)
  rw [← coeff_monomial_same w.length (word x w), ← h.map_word, ← e]
  generalize word x ((w.drop c).take m) = z at h1
  rw [sandwich] at h1
  induction h1 using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨s, -, t, -, rfl⟩ := hz
    simpa only [mul_assoc] using
      hU _ (mul_right_mem_level hl s) _ (mul_left_mem_level t hr) w.length
  | zero => rw [mul_zero, zero_mul, map_zero, coeff_zero]; exact zero_mem _
  | add z z' _ _ h2 h3 => rw [mul_add, add_mul, map_add, coeff_add]; exact add_mem h2 h3
  | neg z _ h2 => rw [mul_neg, neg_mul, map_neg, coeff_neg]; exact neg_mem h2

/-- For `a ≠ 0` the ideal `sandwich γ c a` contains some `level γ m`. -/
private theorem IsNilJustInfinite.exists_level_le_sandwich (h : IsNilJustInfinite x γ) {a : S}
    (ha : a ≠ 0) (c : ℕ) : ∃ m, level γ m ≤ sandwich γ c a := by
  obtain ⟨n₀, hn⟩ := h.exists_word_mem_topPart ha c
  let K : Ideal S :=
    { sandwich γ c a with
      smul_mem' := fun b z hz ↦ by
        rw [smul_eq_mul, ← mul_one (b * z)]
        exact mul_mem_sandwich hz b 1 }
  have : K.IsTwoSided := ⟨fun {z} b hz ↦ by
    rw [← one_mul z]
    exact mul_mem_sandwich hz 1 b⟩
  exact h.exists_level_le K (h.mem_sup_of_topPart hn)

end codimension

/-! ### The filtration by degree is separating -/

section separating

variable {S : Type*} [Ring S] {x : Fin 3 → S} {γ : S →+* S[X]}

/-- For nonzero `a` and `b` some `t` without components of degree less than `c` satisfies
`a * t * b ≠ 0`; in particular the ring is prime. -/
private theorem IsNilJustInfinite.exists_mul_mul_ne_zero (h : IsNilJustInfinite x γ) {a b : S}
    (ha : a ≠ 0) (hb : b ≠ 0) (c : ℕ) : ∃ t ∈ level γ c, a * t * b ≠ 0 := by
  by_contra! hcon
  obtain ⟨m, hm⟩ := h.exists_level_le_sandwich hb c
  obtain ⟨n, hn⟩ := h.exists_level_le_sandwich ha m
  have h1 : level γ m ≤ (AddMonoidHom.mulLeft a).ker :=
    hm.trans ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨s, hs, t, -, rfl⟩
      exact AddMonoidHom.mem_ker.2 (by
        rw [AddMonoidHom.coe_mulLeft, ← mul_assoc, ← mul_assoc, hcon s hs, zero_mul])))
  have h2 : level γ n ≤ ⊥ := hn.trans ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨s, -, t, ht, rfl⟩
    exact AddSubgroup.mem_bot.2 (by rw [mul_assoc, show a * t = 0 from h1 ht, mul_zero])))
  obtain ⟨w, hw, hw0⟩ := h.exists_word_ne_zero n
  exact hw0 (h2 (h.word_mem_level hw.ge))

/-- For a finite set `F` and `a₀ ≠ 0` there are `r` and `s ≠ 0`, both without components of degree
less than `c`, with `a₀ * r ≠ 0` and `s * a * r = 0` for all `a` in `F`. -/
private theorem IsNilJustInfinite.annihilating (h : IsNilJustInfinite x γ) (F : Finset S) {a₀ : S}
    (ha : a₀ ≠ 0) (c : ℕ) :
    ∃ r ∈ level γ c, ∃ s ∈ level γ c, s ≠ 0 ∧ a₀ * r ≠ 0 ∧ ∀ a ∈ F, s * a * r = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw, hw0⟩ := h.exists_word_ne_zero c
    obtain ⟨t, ht, h1⟩ := h.exists_mul_mul_ne_zero ha hw0 c
    exact ⟨t, ht, word x w, h.word_mem_level hw.ge, hw0, fun h0 ↦ h1 (by rw [h0, zero_mul]),
      fun a ha ↦ absurd ha (notMem_empty a)⟩
  | insert b F _ ih =>
    obtain ⟨r, hr, s, hs, hs0, hr0, hF⟩ := ih
    obtain ⟨t, ht, h1⟩ := h.exists_mul_mul_ne_zero hr0 hs0 1
    -- replace `s` by the last nonzero product `(s * b * (r * t)) ^ k * s`
    obtain ⟨N, hN⟩ := h.isNilpotent (mul_left_mem_level (s * b) (mul_left_mem_level r ht))
    have hex : ∃ k, (s * b * (r * t)) ^ k * s = 0 := ⟨N, by rw [hN, zero_mul]⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hs0 (by
      have := Nat.find_spec hex
      rwa [h0, pow_zero, one_mul] at this)
    have hk1 := Nat.find_spec hex
    have hk0 := Nat.find_min hex (m := k) (by lia)
    rw [hk] at hk1
    refine ⟨r * t * s, mul_left_mem_level _ hs, (s * b * (r * t)) ^ k * s,
      mul_left_mem_level _ hs, hk0, by rwa [← mul_assoc, ← mul_assoc], fun a ha ↦ ?_⟩
    obtain rfl | ha := mem_insert.1 ha
    · rw [← hk1, pow_succ]
      simp only [mul_assoc]
    · have e : (s * b * (r * t)) ^ k * s * a * (r * t * s) =
          (s * b * (r * t)) ^ k * (s * a * r) * (t * s) := by simp only [mul_assoc]
      rw [e, hF a ha, mul_zero, zero_mul]

/-- If moreover `a₀` has no component of degree zero, then `r` can be chosen so that it does not
commute with `a₀`. -/
private theorem IsNilJustInfinite.annihilating' (h : IsNilJustInfinite x γ) (F : Finset S)
    {a₀ : S} (ha : a₀ ≠ 0) (ha' : a₀ ∈ level γ 1) (c : ℕ) :
    ∃ r ∈ level γ c, ∃ s ∈ level γ c, s ≠ 0 ∧ a₀ * r ≠ r * a₀ ∧ ∀ a ∈ F, s * a * r = 0 := by
  obtain ⟨r, hr, s, hs, hs0, hr0, hF⟩ := h.annihilating F ha c
  by_cases hcomm : ∃ t, a₀ * (r * t) ≠ r * t * a₀
  · obtain ⟨t, ht⟩ := hcomm
    exact ⟨r * t, mul_right_mem_level hr t, s, hs, hs0, ht, fun a ha ↦ by
      rw [← mul_assoc, hF a ha, zero_mul]⟩
  push Not at hcomm
  exfalso
  -- otherwise `a₀` is central
  have h1 : a₀ * r = r * a₀ := by simpa only [mul_one] using hcomm 1
  have h2 : ∀ t, r * (a₀ * t - t * a₀) = 0 := fun t ↦ by
    rw [mul_sub, ← mul_assoc, ← h1, mul_assoc, hcomm t, mul_assoc, sub_self]
  have h3 : ∀ t, a₀ * t = t * a₀ := by
    intro t
    by_contra hne
    obtain ⟨u, -, hu⟩ := h.exists_mul_mul_ne_zero (a := r)
      (fun h0 ↦ hr0 (by rw [h0, mul_zero])) (sub_ne_zero.2 hne) 0
    have e : r * u * (a₀ * t - t * a₀) =
        r * (a₀ * (u * t) - u * t * a₀) - r * (a₀ * u - u * a₀) * t := by noncomm_ring
    exact hu (by rw [e, h2, h2, zero_mul, sub_zero])
  -- and a central element of a prime ring that is not zero is not nilpotent
  have h4 : ∀ k, a₀ ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact fun h0 ↦ ha (by rw [← mul_one a₀, h0, mul_zero])
    | succ k ih =>
      intro h0
      obtain ⟨u, -, hu⟩ := h.exists_mul_mul_ne_zero ih ha 0
      exact hu (by rw [mul_assoc, ← h3 u, ← mul_assoc, ← pow_succ, h0, zero_mul])
  obtain ⟨N, hN⟩ := h.isNilpotent ha'
  exact h4 N hN

/-- The groups `level γ m` form a separating filtration of the ring. -/
private theorem IsNilJustInfinite.isSeparating (h : IsNilJustInfinite x γ) :
    IsSeparating (level γ) where
  two := h.two
  zero := mem_level_zero
  anti hmn _ ha k hk := ha k (hk.trans_le hmn)
  mul := mul_mem_level
  split {a b y} hy := by
    refine (AddSubgroup.closure_le _).2 ?_ (h.mem_closure_words hy)
    rintro _ ⟨w, hw, rfl⟩
    refine AddSubgroup.subset_closure ⟨word x (w.take a), h.word_mem_level ?_, word x (w.drop a),
      h.word_mem_level ?_, ?_⟩
    · rw [List.length_take]; lia
    · rw [List.length_drop]; lia
    · rw [← word_append, List.take_append_drop]
  eq_zero {a} ha := by
    rw [← h.sum_coeff a]
    exact sum_eq_zero fun n _ ↦ ha (n + 1) n n.lt_succ_self
  infinite := by
    -- nonzero words of different lengths are different
    choose w hw hw0 using h.exists_word_ne_zero
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ word x (w (n + 2)))
      (fun m n hmn ↦ ?_) fun n ↦ h.word_mem_level (by rw [hw]; lia)
    by_contra hne
    have h1 : (γ (word x (w (m + 2)))).coeff (m + 2) = (γ (word x (w (n + 2)))).coeff (m + 2) :=
      congrArg (fun a ↦ (γ a).coeff (m + 2)) hmn
    rw [h.map_word, h.map_word, hw, hw, coeff_monomial_same,
      coeff_monomial_of_ne _ (by lia)] at h1
    exact hw0 _ h1
  le_closure := h.exists_level_le_sandwich
  annihilating := h.annihilating
  annihilating' := h.annihilating'

/-- The elements without components of degree less than two are generated, under addition and
multiplication, by the words of length two and three. -/
private theorem IsGradedBy.exists_finite_generators (h : IsGradedBy x γ) :
    ∃ T : Set S, T.Finite ∧ T ⊆ level γ 2 ∧
      ∀ P : AddSubgroup S, T ⊆ P → (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) → level γ 2 ≤ P := by
  refine ⟨word x '' {w | w.length = 2} ∪ word x '' {w | w.length = 3},
    ((List.finite_length_eq _ 2).image _).union ((List.finite_length_eq _ 3).image _), ?_,
    fun P hT hP a ha ↦ (AddSubgroup.closure_le _).2 ?_ (h.mem_closure_words ha)⟩
  · rintro _ (⟨w, hw : w.length = 2, rfl⟩ | ⟨w, hw : w.length = 3, rfl⟩)
    · exact h.word_mem_level hw.ge
    · exact h.word_mem_level (by lia)
  · rintro _ ⟨w, hw, rfl⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      obtain h2 | h3 | h4 : n = 2 ∨ n = 3 ∨ 4 ≤ n := by lia
      · exact hT (Or.inl ⟨w, hn.trans h2, rfl⟩)
      · exact hT (Or.inr ⟨w, hn.trans h3, rfl⟩)
      · rw [← List.take_append_drop 2 w, word_append]
        have e1 : (w.take 2).length = 2 := by rw [List.length_take]; lia
        have e2 : (w.drop 2).length = n - 2 := by rw [List.length_drop, hn]
        exact hP _ (hT (Or.inl ⟨_, e1, rfl⟩)) _ (ih (n - 2) (by lia) _ (by lia) e2)

/-- For `g` in the group, `g - 1` is a nilpotent matrix, so `g` has finite order. -/
private theorem IsNilJustInfinite.isOfFinOrder (h : IsNilJustInfinite x γ)
    (g : elemGroup (level γ) 2) : IsOfFinOrder g := by
  obtain ⟨z, hz⟩ : ∃ z, z = (g : GL₃ S).val - 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := h.nil z fun a b ↦ by
    rw [hz]
    exact sub_one_mem h.isSeparating.toIsFiltration g.2 a b 0 two_pos
  have hS : Nontrivial S := by
    obtain ⟨w, -, hw⟩ := h.exists_word_ne_zero 0
    exact ⟨_, _, hw⟩
  have : CharP S 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h.two
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 ^ N, by positivity, Subtype.ext (Units.ext ?_)⟩
  have e : (g : GL₃ S).val = 1 + z := by rw [hz, add_sub_cancel]
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, e,
    add_pow_char_pow_of_commute 2 N (Commute.one_left z), one_pow,
    pow_eq_zero_of_le Nat.lt_two_pow_self.le hN, add_zero]
  rfl

end separating

/--
**Finitely generated hereditarily just infinite torsion groups exist.** There is a finitely
generated hereditarily just infinite group $G$ in which every element has finite order.

This answers Kourovka 15.18(a) positively; the problem is reported solved by Ershov and
Jaikin-Zapirain.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 15.18 (L. Bartholdi, R. I.
Grigorchuk, Z. Šunić) (not read; unverified); resolution: M. Ershov and A. Jaikin-Zapirain, Groups
of positive weighted deficiency and their applications, J. Reine Angew. Math. 677 (2013), 71-134,
arXiv:1007.1489, https://arxiv.org/abs/1007.1489 (not read; unverified).
-/
public theorem fgHereditarilyJustInfiniteTorsionGroup_holds :
    fgHereditarilyJustInfiniteTorsionGroup := by
  obtain ⟨S, _, x, γ, h⟩ := exists_isNilJustInfinite
  obtain ⟨T, hfin, hT, hgen⟩ := h.exists_finite_generators
  have hfg := fg_elemGroup hfin hT hgen
  exact ⟨elemGroup (level γ) 2, inferInstance, hfg,
    isHereditarilyJustInfinite_elemGroup h.isSeparating hfg, h.isOfFinOrder⟩

end MathlibExt.GroupTheory.HereditarilyJustInfiniteGroupsKourovka15Problem18Wanted
