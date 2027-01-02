/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Oblivious MAX-E3SAT approximation

Evaluate all affine Boolean functions on the binary labels of the variables. Each choice of
coefficients is a seed, and all seeds give equal weight to every pattern on up to three distinct
variables. The family depends only on the number of variables, not on the clauses.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-Aug12.pdf),
Found. Trends Theor. Comput. Sci. 7 (2012), §3.5.5, Definition 3.31, for limited independence.
-/

public section

namespace Cslib.Algorithms.SAT.MaxSAT.ThreeWise

/-- A seed consists of a constant coefficient and `⌈log₂ n⌉` binary coefficients. -/
abbrev Seed (n : ℕ) := Fin (Nat.clog 2 n + 1) → ZMod 2

private def row {n : ℕ} (i : Fin n) : Seed n :=
  Fin.cons 1 fun j => if i.val.testBit j.val then 1 else 0

private theorem row_injective (n : ℕ) : Function.Injective (row (n := n)) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < Nat.clog 2 n
  · have hh := congrFun h (Fin.succ ⟨p, hp⟩)
    change (if i.val.testBit p then (1 : ZMod 2) else 0) =
      (if j.val.testBit p then 1 else 0) at hh
    cases hi : i.val.testBit p <;> cases hj : j.val.testBit p <;> simp_all
  · have hpow : n ≤ 2 ^ p := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (j.isLt.trans_le hpow)]

/-- Evaluate the seed's affine function on the binary label of each variable. -/
def assignment {n : ℕ} (s : Seed n) (i : Fin n) : Bool :=
  decide ((∑ j, row i j * s j) ≠ 0)

/-- The formula-independent finite family obtained by evaluating every seed. -/
def assignments (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.image (assignment (n := n))

/-- There are `2 ^ (⌈log₂ n⌉ + 1)` seeds, including the constant coefficient. -/
theorem card_seed (n : ℕ) : Fintype.card (Seed n) = 2 ^ (Nat.clog 2 n + 1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For any positive number `n` of variables, the oblivious family contains fewer than `4*n`
assignments. The family is obtained by evaluating fewer than `4*n` seeds. -/
theorem card_seed_lt_and_card_assignments_lt {n : ℕ} (hn : 0 < n) :
    Fintype.card (Seed n) < 4 * n ∧ (assignments n).card < 4 * n := by
  have h : Fintype.card (Seed n) < 4 * n := by
    rw [card_seed]
    by_cases h1 : n = 1
    · subst n
      simp [Nat.clog_one_right]
    · have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
      have hpos := Nat.clog_pos (by decide : 1 < 2) (show 1 < n by omega)
      have hexp : Nat.clog 2 n + 1 = (Nat.clog 2 n - 1) + 2 := by omega
      rw [hexp, pow_add]
      change 2 ^ (Nat.clog 2 n - 1) < n at hlt
      omega
  refine ⟨h, lt_of_le_of_lt ?_ h⟩
  rw [← Finset.card_univ]
  exact Finset.card_image_le

/-- Decode the binary digits of the index as the seed coefficients, least significant first. -/
def seedAt (n : ℕ) (j : Fin (2 ^ (Nat.clog 2 n + 1))) : Seed n :=
  fun k => if j.val.testBit k.val then 1 else 0

/-- Enumerating binary indices visits each seed exactly once. -/
theorem seedAt_bijective (n : ℕ) : Function.Bijective (seedAt n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hp : p < Nat.clog 2 n + 1
    · have hh := congrFun h ⟨p, hp⟩
      change (if a.val.testBit p then (1 : ZMod 2) else 0) =
        (if b.val.testBit p then 1 else 0) at hh
      cases ha : a.val.testBit p <;> cases hb : b.val.testBit p <;> simp_all
    · have hpow : 2 ^ (Nat.clog 2 n + 1) ≤ 2 ^ p :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le hpow),
        Nat.testBit_lt_two_pow (b.isLt.trans_le hpow)]
  · rw [Fintype.card_fin, card_seed]

/-- The assignments `assignment (seedAt n j)` in increasing order of `j`, for
`0 ≤ j < 2 ^ (Nat.clog 2 n + 1)`. -/
def enumerate (n : ℕ) : List (Fin n → Bool) :=
  (List.finRange (2 ^ (Nat.clog 2 n + 1))).map (fun j => assignment (seedAt n j))

/-- The executable list and the finite family have the same members. -/
theorem mem_enumerate_iff {n : ℕ} {x : Fin n → Bool} : x ∈ enumerate n ↔ x ∈ assignments n := by
  simp only [enumerate, assignments, List.mem_map, List.mem_finRange, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨seedAt n j, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨j, rfl⟩ := (seedAt_bijective n).surjective s
    exact ⟨j, rfl⟩

/-- For `n > 0`, the output list has length less than `4*n`, and its length times `n`
times `⌈log₂ n⌉ + 1` is no greater than `4*n*n*(n+1)`. This is a bound on the number
of terms in the dot products for all output bits, not a machine runtime. -/
theorem length_enumerate_and_product_count {n : ℕ} (hn : 0 < n) :
    (enumerate n).length < 4 * n ∧
      (enumerate n).length * n * (Nat.clog 2 n + 1) ≤ 4 * n * n * (n + 1) := by
  have hlen : (enumerate n).length = Fintype.card (Seed n) := by
    rw [enumerate, List.length_map, List.length_finRange, card_seed]
  have hlt := (card_seed_lt_and_card_assignments_lt hn).1
  have hlog : Nat.clog 2 n ≤ n :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  refine ⟨hlen.trans_lt hlt, ?_⟩
  gcongr
  exact (hlen.trans_lt hlt).le

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide +kernel : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private theorem independent_rows {n k : ℕ} (hk : k ≤ 3) (v : Fin k ↪ Fin n) :
    LinearIndependent (ZMod 2) (fun i => row (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let S : Finset (Fin k) := Finset.univ.filter fun j => c j = 1
  have hsum : ∑ j ∈ S, row (v j) = 0 := by
    rw [show S = Finset.univ.filter (fun j => c j = 1) from rfl, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
    rcases bit_cases (c j) with h | h <;> simp [h]
  have hcast : (S.card : ZMod 2) = 0 := by
    have h0 := congrFun hsum 0
    simpa only [Finset.sum_apply, row, Fin.cons_zero, Pi.zero_apply,
      Finset.sum_const, nsmul_one] using h0
  have hle : S.card ≤ k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ S))
  obtain ⟨q, hq⟩ := ZMod.natCast_eq_zero_iff_even.mp hcast
  have hs : S.card = 0 ∨ S.card = 2 := by omega
  rcases hs with hs | hs
  · rcases bit_cases (c i) with h | h
    · exact h
    · have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [Finset.card_eq_zero.mp hs] at hi
      exact (Finset.notMem_empty i hi).elim
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hs
    rw [hS, Finset.sum_pair hab] at hsum
    have he : row (v a) = row (v b) := by
      calc
        row (v a) = -row (v b) := eq_neg_of_add_eq_zero_left hsum
        _ = row (v b) := funext fun j => ZMod.neg_eq_self_mod_two _
    exact (hab (v.injective (row_injective n he))).elim

private def restriction {n k : ℕ} (v : Fin k ↪ Fin n) : Seed n →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  Matrix.mulVecLin (Matrix.of fun (i : Fin k) (j : Fin (Nat.clog 2 n + 1)) => row (v i) j)

private theorem restriction_surjective {n k : ℕ} (hk : k ≤ 3) (v : Fin k ↪ Fin n) :
    Function.Surjective (restriction v) := by
  rw [← LinearMap.range_eq_top, restriction, Matrix.range_mulVecLin]
  exact span_flip_eq_top_iff_linearIndependent.mpr (independent_rows hk v)

/-- **For finite commutative additive groups $\alpha$ and $\beta$ and a surjective additive map
$f : \alpha \to \beta$, every fiber of $f$ has $|\alpha|/|\beta|$ elements.** For every
$t \in \beta$, the number of $s \in \alpha$ with $f(s) = t$, multiplied by $|\beta|$, is
$|\alpha|$.

Source: derived here. -/
theorem card_fiber_mul {α β : Type*} [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β] [DecidableEq β]
    (f : α →+ β) (hf : Function.Surjective f) (t : β) :
    (Finset.univ.filter (fun s => f s = t)).card * Fintype.card β = Fintype.card α := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  rw [Finset.sum_congr rfl fun x _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf x) (hf t),
    Finset.sum_const, smul_eq_mul, Finset.card_univ] at h
  rw [Finset.card_univ] at h
  simpa [Finset.filter_filter, Nat.mul_comm] using h.symm

/-- On any `k ≤ 3` distinct variables, each Boolean pattern is attained by the same fraction
`2⁻ᵏ` of the seeds, expressed without division. -/
theorem card_assignment_pattern {n k : ℕ} (hk : k ≤ 3) (v : Fin k ↪ Fin n)
    (b : Fin k → Bool) :
    (Finset.univ.filter (fun s : Seed n => ∀ j, assignment s (v j) = b j)).card * 2 ^ k =
      Fintype.card (Seed n) := by
  let t (j : Fin k) : ZMod 2 := if b j then 1 else 0
  have hb : (Finset.univ.filter (fun s : Seed n => ∀ j, assignment s (v j) = b j)) =
      Finset.univ.filter (fun s => restriction v s = t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    apply forall_congr'
    intro j
    change decide ((restriction v s) j ≠ 0) = b j ↔ (restriction v s) j = t j
    rcases bit_cases ((restriction v s) j) with h | h <;> cases hj : b j <;> simp [h, t, hj]
  rw [hb]
  have h := card_fiber_mul (restriction v).toAddMonoidHom (restriction_surjective hk v) t
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

private theorem card_clause_misses_mul_le {n k : ℕ} (hk : k ≤ 3)
    (c : Finset (Lit n)) (hc : k ≤ c.card) :
    (Finset.univ.filter (fun s : Seed n => ¬ clauseSat (assignment s) c)).card * 2 ^ k ≤
      Fintype.card (Seed n) := by
  classical
  obtain ⟨d, hd, hdcard⟩ := Finset.exists_subset_card_eq hc
  by_cases hinj : Set.InjOn (fun l : Lit n => l.1) (d : Set (Lit n))
  · let e : Fin k ≃ d := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe, hdcard])
    let v : Fin k ↪ Fin n := ⟨fun i => (e i).val.1, fun _ _ h =>
      e.injective (Subtype.ext (hinj (e _).property (e _).property h))⟩
    let b : Fin k → Bool := fun i => !(e i).val.2
    have hsub : (Finset.univ.filter (fun s : Seed n => ¬ clauseSat (assignment s) c)) ⊆
        Finset.univ.filter (fun s : Seed n => ∀ i, assignment s (v i) = b i) := by
      intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have hm : assignment s (v i) ≠ (e i).val.2 := fun h =>
        (Finset.mem_filter.mp hs).2 ⟨(e i).val, hd (e i).property, h⟩
      change assignment s (v i) = !(e i).val.2
      cases hx : assignment s (v i) <;> cases hl : (e i).val.2 <;> simp_all
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq
      (card_assignment_pattern hk v b)
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hvar, hne⟩ := hinj
    have hsat (x : Fin n → Bool) : clauseSat x c := by
      have hpol : a.2 ≠ b.2 := fun h => hne (Prod.ext hvar h)
      by_cases hp : x a.1 = a.2
      · exact ⟨a, hd ha, hp⟩
      · refine ⟨b, hd hb, ?_⟩
        rw [← hvar]
        cases hxa : x a.1 <;> cases hpa : a.2 <;> cases hpb : b.2 <;> simp_all
    simp [hsat]

/-- For `k ≤ 3`, if each indexed clause contains at least `k` distinct signed literals, some
assignment in the fixed family misses at most a `2⁻ᵏ` fraction of the clause occurrences.
The inequality is written without division, so it also applies to an empty formula. -/
theorem exists_assignment_misses_le {n k : ℕ} {ι : Type*} (hk : k ≤ 3) (I : Finset ι)
    (F : ι → Finset (Lit n)) (hF : ∀ i ∈ I, k ≤ (F i).card) :
    ∃ x ∈ assignments n, (I.filter (fun i => ¬ clauseSat x (F i))).card * 2 ^ k ≤ I.card := by
  classical
  let S : Finset (Seed n) := Finset.univ
  let miss (s : Seed n) := (I.filter (fun i => ¬ clauseSat (assignment s) (F i))).card
  let missedBy (i : ι) := (S.filter (fun s => ¬ clauseSat (assignment s) (F i))).card
  have hdbl : ∑ s ∈ S, miss s = ∑ i ∈ I, missedBy i := by
    simp only [miss, missedBy, Finset.card_filter]
    exact Finset.sum_comm
  have hle : ∑ i ∈ I, missedBy i * 2 ^ k ≤ S.card * I.card := by
    calc
      _ ≤ ∑ _i ∈ I, Fintype.card (Seed n) :=
        Finset.sum_le_sum fun i hi => card_clause_misses_mul_le hk (F i) (hF i hi)
      _ = S.card * I.card := by simp [S, Nat.mul_comm]
  have hseed : ∃ s ∈ S, miss s * 2 ^ k ≤ I.card := by
    by_contra h
    push Not at h
    have hS : S.Nonempty := ⟨0, Finset.mem_univ _⟩
    have hlt : ∑ _s ∈ S, I.card < ∑ s ∈ S, miss s * 2 ^ k :=
      Finset.sum_lt_sum_of_nonempty hS h
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hdbl, Finset.sum_mul] at hlt
    exact (not_lt_of_ge hle) hlt
  obtain ⟨s, hs, h⟩ := hseed
  exact ⟨assignment s, Finset.mem_image_of_mem _ hs, h⟩

/-- If each clause contains at least three distinct signed literals, some member of the fixed
family satisfies at least seven eighths of the indexed clauses. This includes exact-3-CNF
and counts each occurrence of a repeated clause separately. -/
theorem exists_assignment_seven_eighths {n : ℕ} {ι : Type*} (I : Finset ι)
    (F : ι → Finset (Lit n)) (hF : ∀ i ∈ I, 3 ≤ (F i).card) :
    ∃ x ∈ assignments n, 7 * I.card ≤ 8 * (I.filter (fun i => clauseSat x (F i))).card := by
  obtain ⟨x, hx, hc⟩ := exists_assignment_misses_le (le_refl 3) I F hF
  refine ⟨x, hx, ?_⟩
  have hd := Finset.card_filter_add_card_filter_not (s := I) (fun i => clauseSat x (F i))
  omega

private def evenWord (x : Fin 3 → Bool) : Fin 4 → Bool :=
  Fin.snoc x (Bool.xor (Bool.xor (x 0) (x 1)) (x 2))

private def excluding (x : Fin 3 → Bool) : Finset (Lit 4) :=
  Finset.univ.image fun i => (i, !evenWord x i)

private theorem card_excluding (x : Fin 3 → Bool) : (excluding x).card = 4 := by
  rw [excluding, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

private theorem even_parity_of_mem {x : Fin 4 → Bool} (hx : x ∈ assignments 4) :
    x 3 = Bool.xor (Bool.xor (x 0) (x 1)) (x 2) := by
  have h : ∀ x ∈ enumerate 4, x 3 = Bool.xor (Bool.xor (x 0) (x 1)) (x 2) := by
    decide +kernel
  exact h x (mem_enumerate_iff.mpr hx)

/-- On four variables there is a formula of eight clauses, each containing four distinct
signed literals, for which every member of the fixed family misses at least one clause. -/
theorem exists_widthFour_counterexample :
    ∃ F : (Fin 3 → Bool) → Finset (Lit 4), (∀ i, (F i).card = 4) ∧
      ∀ x ∈ assignments 4,
        1 ≤ ((Finset.univ : Finset (Fin 3 → Bool)).filter (fun i => ¬ clauseSat x (F i))).card := by
  refine ⟨excluding, card_excluding, ?_⟩
  intro x hx
  let b : Fin 3 → Bool := fun i => x i.castSucc
  have hw : ∀ i, evenWord b i = x i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (x 0 ^^ x 1 ^^ x 2) = x 3
      exact (even_parity_of_mem hx).symm
    · simp only [evenWord, Fin.snoc_castSucc, b]
  have hm : ¬ clauseSat x (excluding b) := by
    rintro ⟨l, hl, he⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
    change x i = !evenWord b i at he
    rw [hw i] at he
    revert he
    cases x i <;> decide
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩

end Cslib.Algorithms.SAT.MaxSAT.ThreeWise
