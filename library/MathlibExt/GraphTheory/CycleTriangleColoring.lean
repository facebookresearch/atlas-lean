/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-coloring a cycle with a triangle factor

Use three commuting square-zero markers per triangle and multiply two-by-two matrices in
cycle order. A commutator identity lets us group all occurrences of a triangle label without
changing the product; the result is a nonzero scalar matrix. Expanding in three rank-one
color matrices instead, repeated triangle colors kill a term, as do equal adjacent colors
on the open path. Terms with equal first and last colors cancel in pairs. Some proper coloring
of the cycle and the triangles must therefore remain.

F. Petrov, *General Parity Result and Cycle-plus-Triangles Graphs*, arXiv:1512.06205,
pp. 2–4, obtains the coloring result by a signed coefficient argument. The square-zero
matrix calculation used here is a different proof.
-/

namespace MathlibExt.GraphTheory.CycleTriangle
open Finset Matrix

-- A finite family of commuting square-zero markers with a nonzero full product.
private lemma markers (n : ℕ) : ∃ (R : Type) (_ : CommRing R) (_ : CharP R 2)
    (z : Fin n → R), (∀ i, z i ^ 2 = 0) ∧ (∏ i, z i) ≠ 0 := by
  induction n with
  | zero => exact ⟨ZMod 2, inferInstance, inferInstance, Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ n ih =>
    obtain ⟨R, _, _, z, zero, nz⟩ := ih
    let f := TrivSqZeroExt.inlHom R R
    let _ : CharP (DualNumber R) 2 := (f.charP_iff TrivSqZeroExt.inl_injective 2).mp inferInstance
    refine ⟨DualNumber R, inferInstance, inferInstance,
      Fin.cons DualNumber.eps (fun i => f (z i)), ?_, ?_⟩
    · intro i; refine Fin.cases (by simp) (fun j => ?_) i
      simp only [Fin.cons_succ, ← map_pow, zero, map_zero]
    · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ← map_prod]
      intro bad; apply nz
      have eqn := congrArg TrivSqZeroExt.snd bad
      simpa only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul,
        one_mul, zero_add, TrivSqZeroExt.snd_zero, f, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.fst_inl] using eqn

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

section Matrices
variable {ι R : Type*} [CommRing R] [CharP R 2]

private def entry (s x y : R) : Mat R := !![s, x; y, s]
private def bracket (x y : ι → R) (i j : ι) := x i * y j + y i * x j

private lemma commute_step (s x y : ι → R) (i j : ι) :
    entry (s i) (x i) (y i) * entry (s j) (x j) (y j) =
      entry (s j) (x j) (y j) * entry (s i) (x i) (y i) + bracket x y i j • (1 : Mat R) := by
  have two : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [entry, bracket, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [two]

private lemma square_step {s x y : R} (ss : s ^ 2 = 0) :
    entry s x y * entry s x y = (x * y) • (1 : Mat R) := by
  have two : (2 : R) = 0 := CharP.cast_eq_zero R 2
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [entry, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [ss, two]

omit [CharP R 2] in
private lemma absorb_step {s x y : R} (xx : x ^ 2 = 0) (yy : y ^ 2 = 0) :
    (x * y) • entry s x y = (s * x * y) • (1 : Mat R) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [entry] <;> ring_nf <;> simp [xx, yy]

omit [CharP R 2] in
private lemma bracket_pair (x y : ι → R) (xx : ∀ i, x i ^ 2 = 0) (yy : ∀ i, y i ^ 2 = 0)
    (i j k : ι) : bracket x y i j * bracket x y i k = (x i * y i) * bracket x y j k := by
  unfold bracket; ring_nf; simp [xx, yy]

private lemma bracket_self (x y : ι → R) (i : ι) : bracket x y i i = 0 := by
  simp [bracket, mul_comm (y i), CharTwo.add_self_eq_zero]

omit [CharP R 2] in
private lemma bracket_kill (x y : ι → R) (xx : ∀ i, x i ^ 2 = 0) (yy : ∀ i, y i ^ 2 = 0)
    (i j : ι) : bracket x y i j * (x i * y i) = 0 := by
  unfold bracket; ring_nf; simp [xx, yy]

end Matrices

private def wordProd {ι R : Type*} [CommRing R] (h : ι → Mat R) (l : List ι) := (l.map h).prod

section Words
variable {ι R : Type*} [CommRing R] [CharP R 2]

private abbrev matrices (s x y : ι → R) (i : ι) := entry (s i) (x i) (y i)

private lemma swap_step (s x y : ι → R) (p q : List ι) (i k : ι) :
    wordProd (matrices s x y) (p ++ i :: k :: q) =
      wordProd (matrices s x y) (p ++ k :: i :: q) +
        bracket x y i k • wordProd (matrices s x y) (p ++ q) := by
  simp only [wordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← mul_assoc (matrices s x y i), commute_step, add_mul, mul_add, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_assoc (matrices s x y k)]

omit [CharP R 2] in
private lemma absorb_middle (h : ι → Mat R) (p q : List ι) (i : ι) {a b : R}
    (eqn : a • h i = b • (1 : Mat R)) :
    a • wordProd h (p ++ i :: q) = b • wordProd h (p ++ q) := by
  simp only [wordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, eqn, Matrix.smul_mul, one_mul, Matrix.mul_smul]

variable [DecidableEq ι]

private def Balanced (w : List ι) (i j : ι) : Prop :=
  w.count i = 2 ∧ w.count j = 2 ∧ ∀ t, t ≠ i → t ≠ j → w.count t = 0 ∨ w.count t = 3

private lemma split_two (w : List ι) (i : ι) (cnt : w.count i = 2) :
    ∃ p u q, w = p ++ i :: (u ++ i :: q) := by
  induction w with
  | nil => simp at cnt
  | cons k w ih =>
    by_cases e : k = i
    · subst k
      have h : w.count i + 1 = 2 := by simpa using cnt
      have hi : i ∈ w := List.count_pos_iff.mp (by omega)
      obtain ⟨u, q, eqn⟩ := List.append_of_mem hi
      exact ⟨[], u, q, by simp [eqn]⟩
    · obtain ⟨p, u, q, rfl⟩ := ih (by simpa [List.count_cons, e] using cnt)
      exact ⟨k :: p, u, q, rfl⟩

-- Removing two letters from different triples leaves a term annihilated by their
-- commutator. Slide the two copies of i together. A crossing of k transfers the
-- same problem to j and k in a shorter word.
private lemma annihilate (s x y : ι → R) (ss : ∀ i, s i ^ 2 = 0) (xx : ∀ i, x i ^ 2 = 0)
    (yy : ∀ i, y i ^ 2 = 0) (w : List ι) (i j : ι) (ne : i ≠ j) (bal : Balanced w i j) :
    bracket x y i j • wordProd (matrices s x y) w = 0 := by
  let H := matrices s x y
  generalize len : w.length = N
  induction N using Nat.strong_induction_on generalizing w i j with
  | ind N ih =>
    obtain ⟨p, u, q, rfl⟩ := split_two w i bal.1
    induction u generalizing p with
    | nil =>
      simp only [List.nil_append, wordProd, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons]
      rw [← mul_assoc (matrices s x y i), square_step (ss i), Matrix.smul_mul, one_mul,
        Matrix.mul_smul, smul_smul, bracket_kill x y xx yy, zero_smul]
    | cons k u hu =>
      let rest := u ++ i :: q
      change bracket x y i j • wordProd H (p ++ i :: k :: rest) = 0
      rw [show wordProd H (p ++ i :: k :: rest) = _ from swap_step s x y p rest i k, smul_add]
      have counts (t : ι) : (p ++ i :: (k :: u ++ i :: q)).count t =
          (p ++ u ++ q).count t + (if k = t then 1 else 0) + 2 * (if i = t then 1 else 0) := by
        simp only [List.count_append, List.count_cons, beq_iff_eq, List.cons_append]; omega
      have eqc (t : ι) : ((p ++ [k]) ++ i :: (u ++ i :: q)).count t =
          (p ++ i :: (k :: u ++ i :: q)).count t := by
        simp only [List.count_append, List.count_cons, beq_iff_eq, List.count_nil]; omega
      have newbal : Balanced ((p ++ [k]) ++ i :: (u ++ i :: q)) i j := by
        refine ⟨(eqc i).trans bal.1, (eqc j).trans bal.2.1, fun t ti tj => ?_⟩
        rw [eqc]; exact bal.2.2 t ti tj
      have first := hu (p ++ [k]) newbal (by simp_all [List.length_append])
      rw [show p ++ k :: i :: rest = (p ++ [k]) ++ i :: (u ++ i :: q) from by simp [rest],
        first, zero_add, smul_smul, bracket_pair x y xx yy]
      by_cases kj : k = j
      · subst k; rw [bracket_self, mul_zero, zero_smul]
      have ki : k ≠ i := by
        rintro rfl; have hi := bal.1; rw [counts] at hi; simp only [ite_true] at hi; omega
      have new : Balanced (p ++ u ++ q) j k := by
        have hi := bal.1; rw [counts] at hi; simp only [ite_eq_right ki, ite_true] at hi
        have cj := bal.2.1; rw [counts] at cj; simp only [ite_eq_right kj, ite_eq_right ne] at cj
        have ck := bal.2.2 k ki kj; simp only [counts k, ite_true, ite_eq_right ki.symm] at ck
        refine ⟨by omega, by omega, ?_⟩
        intro t tj tk
        by_cases ti : t = i
        · subst t; left; omega
        · have ct := bal.2.2 t ti tj
          simpa only [counts t, ite_eq_right (Ne.symm ti), ite_eq_right (Ne.symm tk), Nat.mul_zero,
            Nat.add_zero] using ct
      have short : (p ++ u ++ q).length < N := by
        simp_all only [List.length_append, List.length_cons]; omega
      have small := ih _ short (p ++ u ++ q) j k (Ne.symm kj) new rfl
      have collapse := absorb_middle H (p ++ u) q i (absorb_step (s := s i) (xx i) (yy i))
      rw [mul_comm (x i * y i), ← smul_smul, show p ++ rest = (p ++ u) ++ i :: q by simp [rest],
        collapse, smul_comm, small, smul_zero]

private lemma perm_run (s x y : ι → R) (ss : ∀ i, s i ^ 2 = 0) (xx : ∀ i, x i ^ 2 = 0)
    (yy : ∀ i, y i ^ 2 = 0) {l l' : List ι} (perm : l.Perm l') (p : List ι)
    (three : ∀ t, (p ++ l).count t = 3) :
    wordProd (matrices s x y) (p ++ l) = wordProd (matrices s x y) (p ++ l') := by
  induction perm generalizing p with
  | nil => rfl
  | cons i perm ih => simpa using ih (p ++ [i]) (by simpa using three)
  | swap i j tail =>
    by_cases eqn : j = i
    · subst j; rfl
    have count (t : ι) := three t
    simp only [List.count_append, List.count_cons, beq_iff_eq] at count
    have bal : Balanced (p ++ tail) j i := by
      refine ⟨?_, ?_, fun t tj ti => .inr ?_⟩
      · have := count j; simp only [ite_eq_right (Ne.symm eqn), ite_true] at this
        rw [List.count_append]; omega
      · have := count i; simp only [ite_eq_right eqn, ite_true] at this
        rw [List.count_append]; omega
      · simpa only [ite_eq_right (Ne.symm tj), ite_eq_right (Ne.symm ti), add_zero,
          List.count_append] using count t
    rw [swap_step, annihilate s x y ss xx yy _ _ _ eqn bal, add_zero]
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ p three).trans (ih₂ p (fun t => (h₁.append_left p).count_eq t ▸ three t))

private def tripleList (l : List ι) := l.flatMap fun t => [t, t, t]

private lemma triple_count (l : List ι) (t : ι) : (tripleList l).count t = 3 * l.count t := by
  induction l with
  | nil => simp [tripleList]
  | cons a l ih =>
    change (a :: a :: a :: tripleList l).count t = _
    simp only [List.count_cons, beq_iff_eq, ih]; split <;> omega

omit [DecidableEq ι] in
private lemma triple_run (s x y : ι → R) (ss : ∀ i, s i ^ 2 = 0) (xx : ∀ i, x i ^ 2 = 0)
    (yy : ∀ i, y i ^ 2 = 0) (l : List ι) :
    wordProd (matrices s x y) (tripleList l) = (l.map (fun i => s i * x i * y i)).prod • 1 := by
  induction l with
  | nil => simp [tripleList, wordProd]
  | cons i l ih =>
    change matrices s x y i * (matrices s x y i * (matrices s x y i *
      wordProd (matrices s x y) (tripleList l))) = _
    rw [← mul_assoc (matrices s x y i), square_step (ss i), Matrix.smul_mul, one_mul,
      ← Matrix.smul_mul, absorb_step (s := s i) (xx i) (yy i), Matrix.smul_mul, one_mul, ih,
      smul_smul]; rfl

private lemma run_certificate {n m : ℕ} (e : Fin m ≃ Fin n × Fin 3) (s x y : Fin n → R)
    (ss : ∀ i, s i ^ 2 = 0) (xx : ∀ i, x i ^ 2 = 0) (yy : ∀ i, y i ^ 2 = 0) :
    (List.ofFn (fun j => matrices s x y (e j).1)).prod = (∏ i, s i * x i * y i) • 1 := by
  classical
  let L := List.ofFn fun j => (e j).1
  have count (i : Fin n) : L.count i = 3 := by
    dsimp only [L]; rw [List.count_ofFn]; apply Eq.trans _ (card_fin 3)
    refine card_bij' (fun j _ => (e j).2) (fun c _ => e.symm (i, c))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro c _; simp
    · intro j hj; apply e.injective; simp only [e.apply_symm_apply]
      exact Prod.ext ((mem_filter.mp hj).2.symm) rfl
    · intro c _; simp
  have perm : L.Perm (tripleList (List.finRange n)) := List.perm_iff_count.mpr fun t => by
    simp [count, triple_count, List.count_finRange]
  have h := perm_run s x y ss xx yy perm [] (by simpa using count)
  simp only [List.nil_append, triple_run s x y ss xx yy, ← List.ofFn_eq_map, List.prod_ofFn] at h
  simpa only [wordProd, L, List.map_ofFn, Function.comp_def] using h

end Words

section Coloring
variable {R : Type*} [CommRing R] [CharP R 2]

private def vec (c : Fin 3) : Fin 2 → R := ![if c = 1 then 0 else 1, if c = 0 then 0 else 1]
private def covec (c : Fin 3) : Fin 2 → R := ![if c = 0 then 0 else 1, if c = 1 then 0 else 1]
private def ends (a b : Fin 3) : Mat R := vecMulVec (vec a) (covec b)
private abbrev paint (a : Fin 3) : Mat R := ends a a

private lemma ends_mul (a b c d : Fin 3) :
    (ends a b : Mat R) * ends c d = if b = c then 0 else ends a d := by
  have delta : (covec b ⬝ᵥ vec c : R) = if b = c then 0 else 1 := by
    fin_cases b <;> fin_cases c <;> simp [vec, covec, dotProduct, Fin.sum_univ_two,
      CharTwo.add_self_eq_zero]
  unfold ends; rw [vecMulVec_mul_vecMulVec, delta]; split <;> simp

-- Multiplying these rank - one matrices tests consecutive colors on the open path.
private lemma path_run (a : Fin 3) (l : List (Fin 3)) :
    wordProd (paint (R := R)) (a :: l) = if (a :: l).IsChain (· ≠ ·) then
      ends a ((a :: l).getLast (by simp)) else 0 := by
  classical
  induction l generalizing a with
  | nil => simp [wordProd]
  | cons b l ih =>
    change (paint a * wordProd paint (b :: l) : Mat R) = _
    rw [ih]; simp only [List.isChain_cons_cons, List.getLast_cons_cons]
    by_cases good : (b :: l).IsChain (· ≠ ·)
    · simp only [good, and_true, ite_true, paint, ends_mul]; by_cases e : a = b <;> simp [e]
    · simp only [good, ite_false, mul_zero, and_false]

omit [CharP R 2] in
private lemma sum_colors (z : Fin 3 → R) :
    (∑ c : Fin 3, z c • (paint c : Mat R)) = entry (z 2) (z 0 + z 2) (z 1 + z 2) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, entry, paint, ends, vec, covec, vecMulVec]

-- Expand the ordered product of sums without commuting any matrix factors.
omit [CharP R 2] in
private lemma distribute {m : ℕ} (f : Fin m → Fin 3 → Mat R) :
    (List.ofFn fun i => ∑ c, f i c).prod =
      ∑ g : Fin m → Fin 3, (List.ofFn fun i => f i (g i)).prod := by
  induction m with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl; intro c _; rw [Finset.mul_sum]
    apply sum_congr rfl; intro g _; rw [List.ofFn_succ, List.prod_cons]; rfl

omit [CharP R 2] in
private lemma separate_scalars {m : ℕ} (f : Fin m → R) (g : Fin m → Fin 3) :
    (List.ofFn fun i => f i • (paint (g i) : Mat R)).prod =
      (∏ i, f i) • wordProd paint (List.ofFn g) := by
  induction m with
  | zero => simp [wordProd]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Fin.prod_univ_succ, mul_comm (f 0), List.ofFn_succ (f := g)]; rfl

-- A generator appears twice exactly when two positions in one triangle took the same
-- color. Such a term vanishes; a rainbow assignment uses every marker exactly once.
omit [CharP R 2] in
open scoped Classical in
private lemma full_product {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (z : β → R) (zz : ∀ b, z b ^ 2 = 0) (f : α → β) :
    ∏ a, z (f a) = if Function.Injective f then ∏ b, z b else 0 := by
  classical
  split <;> rename_i h
  · let eqv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨h, Fintype.card_congr e⟩)
    exact eqv.prod_comp z
  · obtain ⟨a, b, ab, ne⟩ := Function.not_injective_iff.mp h
    rw [← mul_prod_erase univ (fun a => z (f a)) (mem_univ a),
      ← mul_prod_erase (univ.erase a) (fun a => z (f a)) (mem_erase.mpr ⟨Ne.symm ne, mem_univ b⟩),
      ← mul_assoc, ab, ← pow_two, zz, zero_mul]

private def pathGood {m : ℕ} (g : Fin m → Fin 3) : Prop := (List.ofFn g).IsChain (· ≠ ·)

open scoped Classical in
private lemma path_fin {m : ℕ} (g : Fin (m + 1) → Fin 3) : wordProd (paint (R := R)) (List.ofFn g) =
    if pathGood g then ends (g 0) (g (Fin.last m)) else 0 := by
  have hn : List.ofFn g ≠ [] := by simp
  have h (l : List (Fin 3)) (ne : l ≠ []) : wordProd (paint (R := R)) l =
      if l.IsChain (· ≠ ·) then ends (l.head ne) (l.getLast ne) else 0 := by
    cases l with
    | nil => contradiction
    | cons a l => exact path_run a l
  have eqn := h (List.ofFn g) hn
  split <;> rename_i good
  · change (List.ofFn g).IsChain (· ≠ ·) at good
    rw [eqn, ite_eq_left good, List.head_ofFn, List.getLast_ofFn]
    congr 2
  · change ¬ (List.ofFn g).IsChain (· ≠ ·) at good
    simpa only [ite_eq_right good] using eqn

private def twist (c : Fin 3) : Equiv.Perm (Fin 3) :=
  if c = 0 then Equiv.swap 1 2 else if c = 1 then Equiv.swap 0 2 else Equiv.swap 0 1

private lemma twist_twice (c z : Fin 3) : twist c (twist c z) = z := by
  fin_cases c <;> fin_cases z <;> decide

private lemma twist_fixed (c z : Fin 3) : twist c z = z ↔ z = c := by
  fin_cases c <;> fin_cases z <;> decide

private def key {m n : ℕ} (e : Fin m ≃ Fin n × Fin 3) (g : Fin m → Fin 3) (i : Fin m) :=
  ((e i).1, g i)

private lemma admissible_perm {m n : ℕ} (e : Fin m ≃ Fin n × Fin 3) (g : Fin m → Fin 3)
    (σ : Equiv.Perm (Fin 3)) :
    (Function.Injective (key e (σ ∘ g)) ∧ pathGood (σ ∘ g)) ↔
      Function.Injective (key e g) ∧ pathGood g := by
  have hkey : Function.Injective (key e (σ ∘ g)) ↔ Function.Injective (key e g) := by
    have eqn : key e (σ ∘ g) = (Equiv.prodCongr (Equiv.refl _) σ) ∘ key e g := rfl
    rw [eqn, Function.Injective.of_comp_iff (Equiv.injective _)]
  have hp : pathGood (σ ∘ g) ↔ pathGood g := by
    simp only [pathGood, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn,
      Function.comp_apply, σ.injective.ne_iff]
  rw [hp, hkey]

private lemma coloring_certificate {n m : ℕ} (e : Fin (m + 1) ≃ Fin n × Fin 3) :
    ∃ g : Fin (m + 1) → Fin 3, Function.Injective (key e g) ∧ pathGood g ∧
      g 0 ≠ g (Fin.last m) := by
  classical
  obtain ⟨R, _, _, vars, sq, top⟩ := markers (m + 1)
  let z (a : Fin n × Fin 3) := vars (e.symm a)
  let T : R := ∏ a, z a
  have nz : T ≠ 0 := fun eqn => top ((e.symm.prod_comp vars).symm.trans eqn)
  let s (i : Fin n) := z (i, 2)
  let x (i : Fin n) := z (i, 0) + s i
  let y (i : Fin n) := z (i, 1) + s i
  have square (a : Fin n × Fin 3) : z a ^ 2 = 0 := sq _
  have tw : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have xx (i) : x i ^ 2 = 0 := by simp [x, s, add_sq, square, tw]
  have yy (i) : y i ^ 2 = 0 := by simp [y, s, add_sq, square, tw]
  have triple (i : Fin n) : s i * x i * y i = ∏ c : Fin 3, z (i, c) := by
    rw [Fin.prod_univ_three]; dsimp only [x, y, s]
    calc
      _ = z (i, 0) * z (i, 1) * z (i, 2) +
          z (i, 2) ^ 2 * (z (i, 0) + z (i, 1) + z (i, 2)) := by ring
      _ = _ := by rw [square]; ring
  have factor : (∏ i, s i * x i * y i) = T := by
    simp_rw [triple]; exact (Fintype.prod_prod_type z).symm
  let M (i : Fin (m + 1)) (c : Fin 3) : Mat R := z ((e i).1, c) • paint c
  have eqn := distribute M
  have lhs : (List.ofFn fun i => ∑ c, M i c).prod = T • (1 : Mat R) := by
    change (List.ofFn fun i => ∑ c, z ((e i).1, c) • (paint c : Mat R)).prod = _
    simp_rw [sum_colors]
    exact (run_certificate e s x y (fun i => square (i, 2)) xx yy).trans (by rw [factor])
  let admissible (g : Fin (m + 1) → Fin 3) := Function.Injective (key e g) ∧ pathGood g
  let val (g : Fin (m + 1) → Fin 3) : Mat R :=
    if admissible g then T • ends (g 0) (g (Fin.last m)) else 0
  have rhs (g : Fin (m + 1) → Fin 3) : (List.ofFn fun i => M i (g i)).prod = val g := by
    change (List.ofFn fun i => z (key e g i) • (paint (g i) : Mat R)).prod = _
    rw [separate_scalars, full_product e z square, path_fin g]
    by_cases h : Function.Injective (key e g) <;> by_cases p : pathGood g <;>
      simp [val, admissible, h, p, T]
  rw [lhs] at eqn; simp_rw [rhs] at eqn
  by_contra bad
  have closed (g : Fin (m + 1) → Fin 3) (hg : admissible g) : g (Fin.last m) = g 0 := by
    by_contra ne; exact bad ⟨g, hg.1, hg.2, Ne.symm ne⟩
  let flip (g : Fin (m + 1) → Fin 3) := twist (g 0) ∘ g
  have atZero (g : Fin (m + 1) → Fin 3) : flip g 0 = g 0 := (twist_fixed _ _).mpr rfl
  have flipOk (g) : admissible (flip g) ↔ admissible g := admissible_perm e g _
  have cancels : ∑ g, val g = 0 := by
    apply Finset.sum_involution (fun g _ => flip g)
    · intro g _
      by_cases hg : admissible g
      · have endeq := closed g hg; have endeq' := closed _ ((flipOk g).mpr hg)
        simp only [val, ite_eq_left hg, ite_eq_left ((flipOk g).mpr hg), endeq, endeq', atZero]
        ext i j; simp [CharTwo.add_self_eq_zero]
      · simp only [val, ite_eq_right hg, ite_eq_right ((flipOk g).not.mpr hg), add_zero]
    · intro g _ ne fix
      have hg : admissible g := by by_contra no; exact ne (by simp [val, no])
      have sur := (Fintype.bijective_iff_injective_and_card (key e g)).mpr
        ⟨hg.1, Fintype.card_congr e⟩
      have all (c : Fin 3) : c = g 0 := by
        obtain ⟨j, hj⟩ := sur.2 ((e 0).1, c)
        have hv : g j = c := congrArg Prod.snd hj
        have hj' : twist (g 0) (g j) = g j := congrFun fix j
        exact hv ▸ (twist_fixed _ _).mp hj'
      exact (by decide : (0 : Fin 3) ≠ 1) ((all 0).trans (all 1).symm)
    · intro _ _; exact mem_univ _
    · intro g _; funext i; change twist (flip g 0) (twist (g 0) (g i)) = _
      rw [atZero, twist_twice]
  rw [cancels] at eqn
  exact nz (by simpa using congrArg (fun A : Mat R => A 0 0) eqn)

end Coloring

private lemma proper_cycle {m : ℕ} (g : Fin (m + 1) → Fin 3) (path : pathGood g)
    (close : g 0 ≠ g (Fin.last m)) {u v : Fin (m + 1)}
    (edge : (SimpleGraph.cycleGraph (m + 1)).Adj u v) :
    g u ≠ g v := by
  have next (a b : Fin (m + 1)) (h : (b - a).val = 1) : g a ≠ g b := by
    by_cases le : a ≤ b
    · rw [Fin.sub_val_of_le le] at h
      have ab : a.val + 1 = b.val := by omega
      have step := List.isChain_iff_getElem.mp path a.val (by simp; have := b.isLt; omega)
      simp only [List.getElem_ofFn] at step
      let j : Fin (m + 1) := ⟨a.val + 1, by have := b.isLt; omega⟩
      change g a ≠ g j at step
      exact (show j = b from Fin.ext ab) ▸ step
    · have ba : b.val < a.val := lt_of_not_ge le
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)] at h
      have zb : b = 0 := Fin.ext (by change b.val = 0; have := a.isLt; omega)
      have la : a = Fin.last m := Fin.ext (by change a.val = m; have := a.isLt; omega)
      simpa [la, zb] using Ne.symm close
  rcases SimpleGraph.cycleGraph_adj'.mp edge with h | h
  · exact Ne.symm (next v u h)
  · exact next u v h

private lemma color_union {n k : ℕ} {V : Type} (T : SimpleGraph V)
    (tri : V ≃ Fin n × Fin 3) (adj : ∀ u v, T.Adj u v ↔ u ≠ v ∧ (tri u).1 = (tri v).1)
    (order : Fin k ≃ V) : (T ⊔ (SimpleGraph.cycleGraph k).map order.toEmbedding).Colorable 3 := by
  cases k with
  | zero => exact ⟨.mk (fun v => (order.symm v).elim0) (fun {v _} _ => (order.symm v).elim0)⟩
  | succ m =>
    let e := order.trans tri
    obtain ⟨g, rainbow, path, close⟩ := coloring_certificate e
    refine ⟨.mk (fun v => g (order.symm v)) ?_⟩
    intro u v edge same
    rcases edge with t | c
    · obtain ⟨neq, block⟩ := (adj u v).mp t
      apply neq; apply order.symm.injective; apply rainbow; apply Prod.ext _ same
      simpa only [key, e, Equiv.trans_apply, Equiv.apply_symm_apply] using block
    · obtain ⟨i, j, edge, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp c
      exact proper_cycle g path close edge (by simpa using same)

end MathlibExt.GraphTheory.CycleTriangle

@[expose] public section

namespace MathlibExt.GraphTheory.CyclePlusTrianglesErdosProblem842Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #842, https://www.erdosproblems.com/842 (status
PROVED). UnsolvedMath record UM-30007057 (`EP-842`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`T` is `n` vertex-disjoint triangles (its vertices are labelled by `Fin n × Fin 3`, adjacent iff
distinct with equal first coordinate); `C` is the image of the cycle graph on `Fin (3n)` under a
bijection; 'all new edges' is `Disjoint T C`. For `n = 1` no such `C` exists. Compared with the
formal-conjectures statement `ErdosProblems/842.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 842: a graph on `3n` vertices that is the union of `n` vertex-disjoint triangles
`T` and an edge-disjoint Hamiltonian cycle `C` has chromatic number at most `3`. -/
def cyclePlusTrianglesThreeColorable : Prop :=
  ∀ (n : ℕ) (V : Type) (T C : SimpleGraph V),
    (∃ e : V ≃ Fin n × Fin 3, ∀ u v, T.Adj u v ↔ u ≠ v ∧ (e u).1 = (e v).1) →
    (∃ e : Fin (3 * n) ≃ V, C = (SimpleGraph.cycleGraph (3 * n)).map e.toEmbedding) →
    Disjoint T C → (T ⊔ C).Colorable 3

/--
Resolved true: Fleischner and Stiebitz proved the cycle-plus-triangles theorem, that every such
graph is `3`-colorable; erdosproblems.com/842 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #842, https://www.erdosproblems.com/842 (status PROVED); resolution: H.
Fleischner and M. Stiebitz, A solution to a colouring problem of P. Erdős, Discrete Math. 101
(1992), 39-48, arXiv:2406.17723, Section 1: Fleischner and Stiebitz (and later Sachs) proved that
gluing vertex-disjoint triangles onto a single cycle always gives a 3-colourable graph, the cycle
plus triangles theorem, answering a question of Erdős; erdosproblems.com/842: the answer is yes,
proved by Fleischner and Stiebitz, https://doi.org/10.1016/0012-365X(92)90588-7.
-/
public theorem cyclePlusTrianglesThreeColorable_holds : cyclePlusTrianglesThreeColorable := by
  rintro n V T C ⟨tri, htri⟩ ⟨order, rfl⟩ _
  exact MathlibExt.GraphTheory.CycleTriangle.color_union T tri htri order

end MathlibExt.GraphTheory.CyclePlusTrianglesErdosProblem842Wanted
