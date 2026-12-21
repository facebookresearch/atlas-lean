/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The critical group of a wheel

Index by the number of rim vertices, not the total number of vertices. The hub is the
sink. Starting with the integral graph Laplacian, eliminate consecutive rim firings and
retain the two closing relations forced by going once around the cycle.
-/
namespace SimpleGraph.WheelCritical
open Matrix Finset MetaMathlibExt
open scoped Fin.CommRing

/-- **Wheel with the hub distinguished.** `wheel n` is the wheel with `n` rim vertices: `none` is
the hub, adjacent to every rim vertex; `some i` is rim vertex `i`, for `i = 0, …, n − 1` numbered
around the rim, and two rim vertices are adjacent exactly when they are adjacent in Mathlib's
`cycleGraph n`, that is, when their indices differ by one modulo `n` (a single edge for `n = 2`, no
edges for `n ≤ 1`). Thus `wheel n` has `n+1` vertices.

Source: Cho, Dochtermann, Inagaki, Oh, Snustad and Zacovic, [*Chip-firing and critical groups of signed graphs*, Definition 4.10, p. 24](https://arxiv.org/pdf/2306.09315v2#page=24). -/
@[expose] public def wheel (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj a b := match a, b with
    | none, none => False
    | some i, some j => (cycleGraph n).Adj i j
    | _, _ => True
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a)
    · exact id
    · exact (cycleGraph n).loopless.irrefl a⟩

-- The hub and rim cases reduce to a finite cyclic test.
/-- **Decidable wheel adjacency.** Adjacency in `wheel n` is decidable.

Source: Cho et al., [Definition 4.10, p. 24](https://arxiv.org/pdf/2306.09315v2#page=24). -/
public instance wheelDecidable (n : ℕ) : DecidableRel (wheel n).Adj
  | none, none => isFalse id
  | some a, some b => inferInstanceAs (Decidable ((cycleGraph n).Adj a b))
  | none, some _ | some _, none => isTrue trivial

/-- **The integral hub-reduced wheel Laplacian.** For the wheel `wheel n` with `n` rim vertices,
`reduced n` is Mathlib's integer degree-minus-adjacency matrix of `wheel n` with the hub row and
column deleted, keeping the degrees in the whole wheel.

Source: Cho et al., [§4.3, pp. 24–25](https://arxiv.org/pdf/2306.09315v2#page=24), hub as sink. -/
@[expose] public def reduced (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    ((wheel n).lapMatrix ℤ).submatrix some some

/-- **Wheel critical group as an integral cokernel.** For the wheel `wheel n` with `n` rim vertices,
`Critical n` is the quotient of the integer rim configurations `Fin n → ℤ` by the subgroup spanned
by the columns of `reduced n`: two configurations give the same element when they differ by an
integer combination of those columns.

Source: Cho et al., [Definition 2.7, p. 9](https://arxiv.org/pdf/2306.09315v2#page=9), for
the cokernel, and [§4.3, Theorem 4.13, pp. 24–25](https://arxiv.org/pdf/2306.09315v2#page=25),
the unsigned critical group of the wheel. -/
public abbrev Critical (n : ℕ) := (Fin n → ℤ) ⧸ (reduced n).mulVecLin.range.toAddSubgroup

private abbrev unit {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

private lemma rim {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]; constructor
  · rintro (h | h)
    · left; exact (eq_sub_iff_add_eq).mpr (by linear_combination - h)
    · right; exact (sub_eq_iff_eq_add.mp h).trans (add_comm ..)
  · rintro (rfl | rfl) <;> simp

private lemma separate {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i + 1 := by
  intro h; have bad : (2:Fin n) = 0 := by linear_combination - h
  have val := congrArg Fin.val bad; simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at val

private lemma rim_degree {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : (wheel n).degree
    (some i) = 3 := by
  have eq : (wheel n).neighborFinset (some i) = {none, some (i - 1), some (i + 1)} := by
    ext x; rw [mem_neighborFinset]; cases x with
    | none => simp [wheel]
    | some j => simp [wheel, rim hn]
  rw [← card_neighborFinset_eq_degree, eq]; simp [separate hn i]

-- With at least three rim vertices the two cyclic neighbors are distinct, and the third
-- incident edge leads to the deleted hub.
/-- **One rim firing.** For `n ≥ 3` and a rim vertex `i`, the column of `reduced n` at `i` is
`3 eᵢ − eᵢ₋₁ − eᵢ₊₁`: coefficient three at the fired rim vertex and minus one at each rim
neighbor.

Source: Cho et al., [Definition 4.10 and Theorem 4.13, pp. 24–25](https://arxiv.org/pdf/2306.09315v2#page=24); reduced-Laplacian column calculation. -/
public theorem column_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : (reduced n).col i =
    (3 : ℤ) • Pi.single i 1 - Pi.single (i - 1) 1 - Pi.single (i + 1) 1 := by
  ext j
  change ((wheel n).lapMatrix ℤ) (some j) (some i) = _
  rw [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
  change (if some j = some i then _ else 0) - (if (cycleGraph n).Adj j i then 1 else 0) = _
  have ad : (cycleGraph n).Adj j i ↔ j = i - 1 ∨ j = i + 1 :=
    ((cycleGraph n).adj_comm j i).trans (rim hn i j)
  simp only [ad]
  simp only [Option.some.injEq, rim_degree hn, Pi.sub_apply, Pi.smul_apply, Pi.single_apply]
  have diff := separate hn i
  by_cases a : j = i <;> by_cases b : j = i - 1 <;> by_cases c : j = i + 1 <;> simp_all [eq_comm]

/-- **Class of one chip on the rim.** `chip i` is the class in `Critical n` of the standard basis
vector `eᵢ`, one chip on rim vertex `i`.

Source: Cho et al., [§4.3, pp. 24–25](https://arxiv.org/pdf/2306.09315v2#page=25), rim configurations. -/
public def chip {n : ℕ} (i : Fin n) : Critical n := QuotientAddGroup.mk (unit i)

private abbrev proj (n : ℕ) := QuotientAddGroup.mk' (reduced n).mulVecLin.range.toAddSubgroup

private lemma firing {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : (3 : ℤ) • chip i - chip
    (i - 1) - chip (i + 1) = 0 := by
  have mem : (reduced n).col i ∈ (reduced n).mulVecLin.range.toAddSubgroup :=
    ⟨unit i, by simp [unit]⟩
  have h : proj n ((reduced n).col i) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr mem
  rw [column_eq hn, map_sub, map_sub, map_zsmul] at h; exact h

private def eval {n : ℕ} {A : Type*} [AddCommGroup A] (g : Fin n → A) : (Fin n → ℤ) →+ A where
  toFun x := ∑ i, x i • g i
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, sum_add_distrib]

private lemma eval_unit {n : ℕ} {A : Type*} [AddCommGroup A] (g : Fin n → A) (i) : eval g
    (unit i) = g i := by
  change (∑ j, unit i j • g j) = _; unfold unit; simp [Pi.single_apply, ite_smul]

private lemma expand {n : ℕ} (x : Fin n → ℤ) : (∑ i, x i • unit i) = x := by
  ext j; simp [Finset.sum_apply, unit, Pi.single_apply]

private noncomputable def descend {n : ℕ} [NeZero n] (hn : 3 ≤ n) {A : Type*} [AddCommGroup A] (g :
    Fin n → A) (ok : ∀ i, (3 : ℤ) • g i - g (i - 1) - g (i + 1) = 0) : Critical n →+ A :=
  QuotientAddGroup.lift _ (eval g) (by
    rintro v ⟨w, rfl⟩
    change eval g ((reduced n).mulVecLin w) = 0
    rw [← expand w, map_sum, map_sum]; apply sum_eq_zero; intro i _
    rw [map_zsmul, map_zsmul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, column_eq hn,
      map_sub, map_sub, map_zsmul]
    change w i • ((3 : ℤ) • eval g (unit i) - eval g (unit (i - 1)) - eval g (unit (i + 1))) = 0
    rw [eval_unit, eval_unit, eval_unit, ok, zsmul_zero])

private abbrev Plane := ℤ × ℤ

private def step : Plane →+ Plane where
  toFun x := (x.1 + x.2, x.1)
  map_zero' := rfl
  map_add' x y := by ext <;> simp; ring

private def unstep : Plane →+ Plane where
  toFun x := (x.2, x.1 - x.2)
  map_zero' := rfl
  map_add' x y := by ext <;> simp; ring

private def run : ℕ → Plane →+ Plane
  | 0 => AddMonoidHom.id _
  | k + 1 => step.comp (run k)

private def back : ℕ → Plane →+ Plane
  | 0 => AddMonoidHom.id _
  | k + 1 => (back k).comp unstep

private lemma run_add (a b : ℕ) (x : Plane) : run (a + b) x = run a (run b x) := by
  induction a with
  | zero => simp [run]
  | succ a ih => simp only [Nat.succ_add, run, AddMonoidHom.comp_apply, ih]

private lemma inverse_step (x : Plane) : unstep (step x) = x := by ext <;> simp [step, unstep]

private lemma step_inverse (x : Plane) : step (unstep x) = x := by ext <;> simp [step, unstep]

private lemma back_run (k : ℕ) (x : Plane) : back k (run k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [run, back, AddMonoidHom.comp_apply, inverse_step] using ih

private lemma run_back (k : ℕ) (x : Plane) : run k (back k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [run, back, AddMonoidHom.comp_apply, ih, step_inverse]

/-- **Wheel closing map on the integer plane.** `delta n` sends an integer pair `v` to
`Q^(2n) v − v`, where `Q(a,b) = (a+b, a)` is the Fibonacci step.

Source: transfer calculation for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public def delta (n : ℕ) : (ℤ × ℤ) →+ (ℤ × ℤ) := run (n + n) - AddMonoidHom.id Plane

-- Two Fibonacci steps advance by one rim vertex, and after `n` such advances the indices close.
/-- **Two-generator closing presentation of the wheel.** On integer pairs put `Q(a,b) = (a+b, a)`.
`Closing n` is the quotient of `ℤ × ℤ` by the subgroup of all `Q^(2n) v − v`.

Source: transfer presentation derived for Biggs's theorem as stated by Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public abbrev Closing (n : ℕ) := (ℤ × ℤ) ⧸ (delta n).range

private abbrev quot (n : ℕ) := QuotientAddGroup.mk' (delta n).range

private def word (k : ℕ) : Plane := run (k + k) (1, 0)

private lemma word_add (a b : ℕ) : word (a + b) = run (a + a) (word b) := by
  unfold word; rw [show a + b + (a + b) = (a + a) + (b + b) by omega, run_add]

private lemma word_rec (k : ℕ) : word (k + 2) = (3 : ℤ) • word (k + 1) - word k := by
  rw [add_comm k 2, word_add, add_comm k 1, word_add]
  generalize word k = x; ext <;> simp [run, step] <;> ring

private lemma same_lap (n : ℕ) (x : Plane) : quot n (run (n + n) x) = quot n x := by
  apply sub_eq_zero.mp; rw [← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

private lemma period (n i : ℕ) : quot n (word (i + n)) = quot n (word i) := by
  rw [add_comm, word_add, same_lap]

private def label {n : ℕ} (i : Fin n) : Closing n := quot n (word i.val)

private lemma label_cast {n : ℕ} [NeZero n] (k : ℕ) : label (k : Fin n) = quot n (word k) := by
  have many (r q : ℕ) : quot n (word (r + n * q)) = quot n (word r) := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, period, ih]
  change quot n (word (k % n)) = _
  exact (many (k % n) (k/n)).symm.trans (congrArg (fun i => quot n (word i)) (Nat.mod_add_div k n))

private lemma label_ok {n : ℕ} [NeZero n] (i : Fin n) : (3 : ℤ) • label i - label (i - 1) - label
    (i + 1) = 0 := by
  let k := (i - 1).val; have h0 : (k : Fin n) = i - 1 := by
    apply Fin.ext; exact Nat.mod_eq_of_lt (i - 1).isLt
  have h1 : ((k + 1 : ℕ) : Fin n) = i := by push_cast; rw [h0]; abel
  have h2 : ((k + 2 : ℕ) : Fin n) = i + 1 := by push_cast; rw [h0]; ring
  rw [← h0, ← h2, ← h1, label_cast, label_cast, label_cast, word_rec, map_sub, map_zsmul]; abel

private noncomputable def out {n : ℕ} [NeZero n] (hn : 3 ≤ n) := descend hn (@label n) label_ok

private lemma out_chip {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : out hn (chip i) = label i :=
    eval_unit label i

private def interpret {n : ℕ} [NeZero n] : Plane →+ Critical n where
  toFun x := x.1 • chip 0 + x.2 • (chip 1 - (2 : ℤ) • chip (0 : Fin n))
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul]; abel

private lemma read_word {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) : interpret (n := n)
    (word k) = chip (k : Fin n) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [interpret, word, run]
  | one => simp [interpret, word, run, step]
  | more k a b =>
    rw [word_rec, map_sub, map_zsmul, a, b]; have h := firing hn ((k : Fin n) + 1)
    push_cast
    rw [add_sub_cancel_right, show (k : Fin n) + 1 + 1 = (k:Fin n) + 2 by ring] at h
    exact sub_eq_zero.mp h
-- The first two rim weights are (1,0) and (2,1), an integral basis.

private lemma ext_words {A : Type*} [AddCommGroup A] {f g : Plane →+ A} (h0 : f (word 0) = g
    (word 0)) (h1 : f (word 1) = g (word 1)) : f = g := by
  apply AddMonoidHom.ext; rintro ⟨a, b⟩
  have eq : (a, b) = (a - 2 * b) • word 0 + b • word 1 := by
    ext <;> simp [word, run, step]; ring
  rw [eq, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h0, h1]

private lemma closes {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (interpret (n := n)).comp (run
    (n + n)) = interpret := by
  apply ext_words <;> change interpret (run (n + n) (word _)) =
    interpret (word _) <;> rw [← word_add, read_word hn, read_word hn] <;> simp

private noncomputable def inward {n : ℕ} [NeZero n] (hn : 3 ≤ n) : Closing n →+ Critical n :=
    QuotientAddGroup.lift _ interpret (by
  rintro x ⟨v, rfl⟩
  change interpret (run (n + n) v - v) = 0
  rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun (closes hn) v))

private noncomputable def elimination {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Critical n ≃+ Closing n where
  __ := out hn
  invFun := inward hn
  left_inv := by
    intro t; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
    change inward hn (out hn (proj n x)) = proj n x
    rw [← expand x]; simp only [map_sum, map_zsmul]; apply sum_congr rfl; intro i _; congr 1
    change inward hn (out hn (chip i)) = chip i
    rw [out_chip]
    change interpret (word i.val) = _
    rw [read_word hn]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  right_inv := by
    intro t; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
    change out hn (interpret x) = quot n x
    have eq : (out hn).comp interpret = quot n := by
      apply ext_words <;> change out hn (interpret (word _)) =
        _ <;> rw [read_word hn, out_chip, label_cast]
    exact DFunLike.congr_fun eq x

-- The two maps are inverse additive maps, rather than just equality of determinant or order.
/-- **Elimination to two generators retains both closing relations.** With `Q(a,b) = (a+b, a)` on
integer pairs and the rim vertices numbered `0, …, n − 1` around the rim, for `n ≥ 3` rim vertices
`presentation hn` is an additive equivalence from `Critical n` to `Closing n` sending `chip i`, for
`i = 0, …, n − 1`, to the class of `Q^(2i)(1,0)`. Conversely, the classes of `(1, 0)` and `(0, 1)`
correspond to `chip 0` and `chip 1 − 2 • chip 0`.

Source: two-coordinate derivation of the unsigned formula in Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public noncomputable def presentation {n : ℕ} (hn : 3 ≤ n) : Critical n ≃+ Closing n :=
  let _ : NeZero n := ⟨by omega⟩
  elimination hn

private lemma forward_formula (k : ℕ) (x : Plane) : run k x = ((Nat.fib (k + 1) : ℤ) * x.1 +
    (Nat.fib k : ℤ) * x.2, (Nat.fib k : ℤ) * x.1 + ((Nat.fib (k + 1) : ℤ) - Nat.fib k) * x.2) := by
  induction k with
  | zero => ext <;> simp [run]
  | succ k ih =>
    rw [run, AddMonoidHom.comp_apply, ih]
    change _ = (_, _)
    rw [show k.succ + 1 = k + 2 by rfl, Nat.fib_add_two, Nat.cast_add]; ext <;> simp [step]; ring

private lemma back_formula (k : ℕ) (x : Plane) : back k x = (((-1 : ℤ) ^ k) * (((Nat.fib (k + 1) :
    ℤ) - Nat.fib k) * x.1 - (Nat.fib k : ℤ) * x.2), ((-1 : ℤ) ^ k) * ((Nat.fib (k + 1) : ℤ) * x.2 -
      (Nat.fib k : ℤ) * x.1)) := by
  induction k generalizing x with
  | zero => ext <;> simp [back]
  | succ k ih =>
    rw [back, AddMonoidHom.comp_apply, ih]
    rw [show k.succ + 1 = k + 2 by rfl, Nat.fib_add_two, Nat.cast_add, pow_succ]
    ext <;> simp [unstep] <;> ring

private lemma lucas_trace (n : ℕ) :
    (lucasNumber n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [lucasNumber_add_one_eq_fib_add_fib]
    change ((Nat.fib k + Nat.fib (k + 2) : ℕ) : ℤ) = 2 * (Nat.fib (k + 2) : ℤ) - Nat.fib (k + 1)
    rw [Nat.fib_add_two]; push_cast; ring

private def middle (n : ℕ) := run n - back n
-- Pull the difference back by an integral automorphism. Its image does not change.

private lemma range_middle (n : ℕ) : (delta n).range = (middle n).range := by
  have eq (x : Plane) : delta n x = middle n (run n x) := by
    change run (n + n) x - x = run n (run n x) - back n (run n x); rw [run_add, back_run]
  ext v; constructor
  · rintro ⟨x, rfl⟩; exact ⟨run n x, (eq x).symm⟩
  · rintro ⟨x, rfl⟩; exact ⟨back n x, by rw [eq, run_back]⟩

private lemma middle_odd {n : ℕ} (par : Odd n) (x : Plane) : middle n x = ((lucasNumber n :
    ℤ) * x.1, (lucasNumber n : ℤ) * x.2) := by
  change run n x - back n x = _
  rw [forward_formula, back_formula, par.neg_one_pow, lucas_trace]; ext <;> simp <;> ring

private lemma middle_even {n : ℕ} (par : Even n) (x : Plane) : middle n x = ((Nat.fib n : ℤ) *
    (x.1 + 2 * x.2), (Nat.fib n : ℤ) * (2 * x.1 - x.2)) := by
  change run n x - back n x = _
  rw [forward_formula, back_formula, par.neg_one_pow]; ext <;> simp <;> ring

private def residues (a b : ℕ) : Plane →+ ZMod a × ZMod b where
  toFun x := (x.1, x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp

private lemma onto (a b : ℕ) : Function.Surjective (residues a b) := by
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y; exact ⟨(i, j), rfl⟩

private lemma kernel (a b : ℕ) (v : Plane) : v ∈ (residues a b).ker ↔ (a : ℤ) ∣ v.1 ∧ (b :
    ℤ) ∣ v.2 := by
  change ((v.1 : ZMod a), (v.2 : ZMod b)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

private def shear : Plane ≃+ Plane where
  toFun x := (x.1, 2 * x.1 - x.2)
  invFun x := (x.1, 2 * x.1 - x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp; ring

private lemma odd_kernel {n : ℕ} (par : Odd n) : (delta n).range = (residues (lucasNumber n)
    (lucasNumber n)).ker := by
  rw [range_middle]; ext v; rw [kernel]; constructor
  · rintro ⟨x, rfl⟩; rw [middle_odd par]; exact ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩; exact ⟨(a, b), by rw [middle_odd par]; exact Prod.ext ha.symm hb.symm⟩

private lemma even_kernel {n : ℕ} (par : Even n) : (delta n).range = ((residues (Nat.fib n)
    (5 * Nat.fib n)).comp shear.toAddMonoidHom).ker := by
  rw [range_middle]; ext v
  change _ ↔ shear v ∈ (residues _ _).ker
  rw [kernel]; change _ ↔ (Nat.fib n : ℤ) ∣ v.1 ∧ ((5 * Nat.fib n : ℕ) : ℤ) ∣ 2 * v.1 - v.2
  push_cast; constructor
  · rintro ⟨x, rfl⟩; rw [middle_even par]; exact ⟨⟨_, rfl⟩, x.2, by dsimp; ring⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩; refine ⟨(a - 2 * b, b), ?_⟩; rw [middle_even par]; apply Prod.ext
    · dsimp; rw [ha]; ring
    · dsimp; rw [ha] at hb; linear_combination hb

-- This is an additive equivalence from the quotient by the integer reduced Laplacian, not only
-- an order formula.
/-- **Odd wheels have two equal Lucas factors.** For an odd rim length `n ≥ 3`, an additive
equivalence between `Critical n` and `ZMod Lₙ × ZMod Lₙ`, where $L_n$ is `lucasNumber n` ($L_0=2$,
$L_1=1$). It sends the class of a configuration `x` to the two components of `coordinates x` reduced
modulo `Lₙ` (`oddEquiv_apply`).

Source: Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25), recalling Biggs, §9. -/
public noncomputable def oddEquiv {n : ℕ} (hn : 3 ≤ n) (par : Odd n) : Critical n ≃+ ZMod
    (lucasNumber n) × ZMod (lucasNumber n) :=
  (presentation hn).trans ((QuotientAddGroup.quotientAddEquivOfEq (odd_kernel par)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto _ _)))

-- In two rim coordinates the unimodular change `(x,y) ↦ (x,2x−y)` accounts for the second
-- modulus.
/-- **Even wheels have Fibonacci factors with ratio five.** For an even number `n ≥ 3` of rim
vertices, an additive equivalence between `Critical n` and `ZMod Fₙ × ZMod (5 Fₙ)`, where $F_k$ is
`Nat.fib k` ($F_0=0$, $F_1=1$). It sends the class of a configuration `x` with
`coordinates x = (a, b)` to `a` modulo `Fₙ` and `2a−b` modulo `5Fₙ` (`evenEquiv_apply`).

Source: Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25), recalling Biggs, §9. -/
public noncomputable def evenEquiv {n : ℕ} (hn : 3 ≤ n) (par : Even n) : Critical n ≃+ ZMod
    (Nat.fib n) × ZMod (5 * Nat.fib n) :=
  (presentation hn).trans ((QuotientAddGroup.quotientAddEquivOfEq (even_kernel par)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ ((onto _ _).comp shear.surjective)))

/-- **Explicit closing matrix.** The matrix of `delta n` has first column `(F₂ₙ₊₁−1, F₂ₙ)` and
second column `(F₂ₙ, F₂ₙ₊₁−F₂ₙ−1)`, with the subtraction in `ℤ`, where $F_k$ is `Nat.fib k`
($F_0=0$, $F_1=1$).

Source: transfer derivation for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem delta_apply (n : ℕ) (x : ℤ × ℤ) : delta n x = (((Nat.fib (2 * n + 1) :
    ℤ) - 1) * x.1 + (Nat.fib (2 * n) : ℤ) * x.2, (Nat.fib (2 * n) : ℤ) * x.1 + ((Nat.fib
      (2 * n + 1) : ℤ) - Nat.fib (2 * n) - 1) * x.2) := by
  change run (n + n) x - x = _; rw [forward_formula, two_mul]; ext <;> simp <;> ring

-- These are representatives in the two-generator presentation, before either parity quotient.
/-- **Integral coordinates of an arbitrary configuration.** For an integer configuration `x` on the
rim vertices `0, …, n − 1` of `wheel n`, numbered around the rim, `coordinates x` is the sum over
these `i` of `x i • (F₂ᵢ₊₁, F₂ᵢ)`, where $F_k$ is `Nat.fib k` ($F_0=0$, $F_1=1$): a chip at rim
vertex `i` contributes `(F₂ᵢ₊₁, F₂ᵢ)`.

Source: explicit coordinates derived for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
@[expose] public def coordinates {n : ℕ} (x : Fin n → ℤ) : ℤ × ℤ := ∑ i, x i • ((Nat.fib
    (2 * i.val + 1) : ℤ), (Nat.fib (2 * i.val) : ℤ))

private lemma word_fib (i : ℕ) : word i = ((Nat.fib (2 * i + 1) : ℤ), (Nat.fib (2 * i) : ℤ)) := by
  simp [word, forward_formula, two_mul]

private lemma coordinates_eq {n : ℕ} (x : Fin n → ℤ) : coordinates x = ∑ i, x i • word i.val := by
  simp only [coordinates, word_fib]

/-- **Reading the two-generator presentation on a configuration.** For `n ≥ 3`, `presentation hn`
sends the class of an integer configuration `x` to the class of `coordinates x` in `Closing n`.

Source: explicit transfer calculation for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem presentation_apply {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℤ) : presentation hn
    (QuotientAddGroup.mk x) = QuotientAddGroup.mk (coordinates x) := by
  let _ : NeZero n := ⟨by omega⟩
  change out hn (proj n x) = quot n (coordinates x)
  rw [coordinates_eq, map_sum]; conv_lhs => rw [← expand x]; simp only [map_sum, map_zsmul]
  apply sum_congr rfl; intro i _; rw [map_zsmul]; congr 1; exact out_chip hn i

/-- **The odd invariant factors on a configuration.** For odd `n ≥ 3`, `oddEquiv` sends the class of
a configuration `x` to the two components of `coordinates x` reduced modulo `Lₙ`, where $L_n$ is
`lucasNumber n` ($L_0=2$, $L_1=1$).

Source: coordinates for the odd case of Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem oddEquiv_apply {n : ℕ} (hn : 3 ≤ n) (par : Odd n) (x : Fin n → ℤ) :
    oddEquiv hn par (QuotientAddGroup.mk x) = (((coordinates x).1 : ZMod (lucasNumber n)),
      ((coordinates x).2 : ZMod (lucasNumber n))) := by
  unfold oddEquiv; rw [AddEquiv.trans_apply, presentation_apply]; rfl

-- The shear is essential: reducing `b` directly would not necessarily kill a firing vector.
/-- **The even invariant factors on a configuration.** For even `n ≥ 3`, `evenEquiv` sends the class
of a configuration `x` with `coordinates x = (a, b)` to `a` modulo `Fₙ` and `2a−b` modulo `5Fₙ`,
where $F_k$ is `Nat.fib k` ($F_0=0$, $F_1=1$).

Source: coordinates for the even case of Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem evenEquiv_apply {n : ℕ} (hn : 3 ≤ n) (par : Even n) (x : Fin n → ℤ) :
    evenEquiv hn par (QuotientAddGroup.mk x) = (((coordinates x).1 : ZMod (Nat.fib n)), ((2 *
      (coordinates x).1 - (coordinates x).2 : ℤ) : ZMod (5 * Nat.fib n))) := by
  unfold evenEquiv; rw [AddEquiv.trans_apply, presentation_apply]; rfl

/-- **Compare the two wheel residues.** For integer rim configurations `x` and `y`, let
`(a, b) = coordinates x` and `(c, d) = coordinates y`. For even `n`, `equivalent x y` is whether
`a ≡ c (mod Fₙ)` and `2a − b ≡ 2c − d (mod 5Fₙ)`; for odd `n`, whether `a ≡ c` and `b ≡ d (mod Lₙ)`.
Here $F_n$ is `Nat.fib n` ($F_0=0$, $F_1=1$) and $L_n$ is `lucasNumber n` ($L_0=2$, $L_1=1$). This
is defined for every `n`.

Source: decision procedure derived from Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
@[expose] public def equivalent {n : ℕ} (x y : Fin n → ℤ) : Bool :=
  let oddPair (v : ℤ × ℤ) : ZMod (lucasNumber n) × ZMod (lucasNumber n) := (v.1, v.2)
  let evenPair (v : ℤ × ℤ) : ZMod (Nat.fib n) × ZMod (5 * Nat.fib n) := (v.1, (2 * v.1 - v.2 : ℤ))
  if Even n then decide (evenPair (coordinates x) = evenPair (coordinates y))
  else decide (oddPair (coordinates x) = oddPair (coordinates y))

-- This concerns integer linear equivalence, not a legal sequence of topplings.
/-- **Exact decision criterion for integer chip firing.** For `n ≥ 3` rim vertices, `equivalent x y`
is true exactly when `x − y` is `reduced n` times an integer firing vector.

Source: consequence of the isomorphisms for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem equivalent_iff {n : ℕ} (hn : 3 ≤ n) (x y : Fin n → ℤ) :
    equivalent x y = true ↔ ∃ z : Fin n → ℤ, (reduced n) *ᵥ z = x - y := by
  change _ ↔ x - y ∈ (reduced n).mulVecLin.range.toAddSubgroup
  rw [← QuotientAddGroup.eq_iff_sub_mem]; unfold equivalent; dsimp only; split_ifs with h
  · rw [decide_eq_true_eq, ← evenEquiv_apply hn h, ← evenEquiv_apply hn h,
      EmbeddingLike.apply_eq_iff_eq]
  · have o := Nat.not_even_iff_odd.mp h
    rw [decide_eq_true_eq, ← oddEquiv_apply hn o, ← oddEquiv_apply hn o,
      EmbeddingLike.apply_eq_iff_eq]

private lemma lucas_pos (n : ℕ) : 0 < lucasNumber n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [lucasNumber_add_one_eq_fib_add_fib]
    have := Nat.fib_pos.mpr (by omega : 0 < n + 2); omega

-- This follows from the group equivalences rather than replacing them with determinant counts.
/-- **Order of the wheel critical group.** For `n ≥ 3` rim vertices, `Critical n` has `Lₙ²` elements
if `n` is odd and `5 Fₙ²` if `n` is even, where $F_n$ is `Nat.fib n` ($F_0=0$, $F_1=1$) and $L_n$ is
`lucasNumber n` ($L_0=2$, $L_1=1$).

Source: order consequence of Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem cardinality {n : ℕ} (hn : 3 ≤ n) : Nat.card (Critical n) = if Even n then 5 *
    (Nat.fib n) ^ 2 else (lucasNumber n) ^ 2 := by
  let _ : NeZero (Nat.fib n) := ⟨(Nat.fib_pos.mpr (by omega)).ne'⟩
  let _ : NeZero (lucasNumber n) := ⟨(lucas_pos n).ne'⟩
  split_ifs with h
  · rw [Nat.card_congr (evenEquiv hn h).toEquiv, Nat.card_prod]
    simp [Nat.card_eq_fintype_card]; ring
  · rw [Nat.card_congr (oddEquiv hn (Nat.not_even_iff_odd.mp h)).toEquiv, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, pow_two]

private lemma coords_unit {n : ℕ} (i : Fin n) : coordinates (unit i) = word i.val := by
  rw [coordinates_eq]; simp [unit, Pi.single_apply, ite_smul]

/-- **Natural generators for an odd wheel.** For odd `n ≥ 3`, under `oddEquiv` a chip on rim
vertex zero maps to `(1, 0)`, and a chip on vertex one minus two chips on zero maps to `(0, 1)`.

Source: explicit representatives for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem odd_generators {n : ℕ} [NeZero n] (hn : 3 ≤ n) (o : Odd n) : oddEquiv hn o (chip
    (0 : Fin n)) = (1, 0) ∧ oddEquiv hn o (chip (1 : Fin n) - (2 : ℤ) • chip 0) = (0, 1) := by
  have small : 1 < n := by omega
  have img (i : Fin n) : oddEquiv hn o (chip i) = (((word i.val).1 : ZMod (lucasNumber n)),
    ((word i.val).2 : ZMod (lucasNumber n))) := by
    change oddEquiv hn o (QuotientAddGroup.mk (unit i)) = _; rw [oddEquiv_apply, coords_unit]
  constructor
  · rw [img]; simp [word, run]
  · rw [map_sub, map_zsmul, img, img]; ext <;> simp [word, run, step, Nat.mod_eq_of_lt small]

-- Their independent orders are therefore `Fₙ` and `5Fₙ`, not two equal Fibonacci moduli.
/-- **Natural generators for an even wheel.** For even `n ≥ 3`, two chips at rim vertex one
minus three at zero map under `evenEquiv` to the first standard generator `(1, 0)`, and two at
zero minus one at vertex one map to the second, `(0, 1)`.

Source: explicit representatives for Cho et al., [Theorem 4.13, p. 25](https://arxiv.org/pdf/2306.09315v2#page=25). -/
public theorem even_generators {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : Even n) : evenEquiv hn e
    ((2 : ℤ) • chip (1 : Fin n) - (3 : ℤ) • chip 0) = (1, 0) ∧
      evenEquiv hn e ((2 : ℤ) • chip (0 : Fin n) - chip 1) = (0, 1) := by
  have small : 1 < n := by omega
  have img (i : Fin n) : evenEquiv hn e (chip i) =
    (((word i.val).1 : ZMod (Nat.fib n)), ((2 * (word i.val).1 - (word i.val).2 : ℤ) : ZMod
      (5 * Nat.fib n))) := by
    change evenEquiv hn e (QuotientAddGroup.mk (unit i)) = _; rw [evenEquiv_apply, coords_unit]
  constructor <;> simp only [map_sub, map_zsmul, img] <;> ext <;> simp [word, run, step,
    Nat.mod_eq_of_lt small] <;> ring

end SimpleGraph.WheelCritical
