/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic coefficients with prescribed power traces

Newton's identities give a triangular change of coordinates. At an index prime to the
characteristic use the power trace instead of the characteristic coefficient. At a multiple
of the characteristic retain the coefficient itself. Counting in the new coordinates never
requires division by zero.
-/

namespace Matrix.TraceFiber

open Polynomial

variable {K : Type*} [Field K] {n r : ℕ}
private abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev Mon (K : Type*) [Field K] (n : ℕ) := {f : K[X] // f.Monic ∧ f.natDegree = n}
private noncomputable abbrev coeff (A : Mat K n) (j : ℕ) := A.charpolyRev.coeff j
private noncomputable abbrev tr (A : Mat K n) (i : ℕ) := (A ^ (i + 1)).trace
private noncomputable abbrev topVec (A : Mat K n) (r : ℕ) := fun i : Fin r => coeff A (i.val + 1)

private theorem coeff_eq (A : Mat K n) {j : ℕ} (hj : j ≤ n) :
    coeff A j = A.charpoly.coeff (n - j) := by
  rw [coeff, ← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, Fintype.card_fin,
    revAt_le hj]

private theorem realize (f : Mon K n) : ∃ A : Mat K n, A.charpoly = f.val := by
  obtain ⟨f, hm, rfl⟩ := f
  let b := AdjoinRoot.powerBasis hm.ne_zero
  exact ⟨Algebra.leftMulMatrix b.basis b.gen,
    (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm)⟩

private noncomputable def vectorEquiv (K : Type*) [Field K] (n : ℕ) : Mon K n ≃ (Fin n → K) :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv).trans
    (Equiv.arrowCongr Fin.revPerm (Equiv.refl K))

private theorem vector_apply (f : Mon K n) (i : Fin n) :
    vectorEquiv K n f i = f.val.coeff (n - (i.val + 1)) := by
  change f.val.eraseLead.coeff i.rev.val = _
  rw [eraseLead_coeff_of_ne _ (by rw [f.prop.2]; exact i.rev.isLt.ne), Fin.val_rev]

private theorem realizeVec (hr : r ≤ n) (c : Fin r → K) : ∃ A : Mat K n, topVec A r = c := by
  let v (i : Fin n) := if hi : i.val < r then c ⟨i, hi⟩ else 0
  let f := (vectorEquiv K n).symm v
  obtain ⟨A, hA⟩ := realize f
  refine ⟨A, funext fun i => ?_⟩
  rw [topVec, coeff_eq A (by have := i.isLt; omega), hA]
  refine (vector_apply f (i.castLE hr)).symm.trans ?_
  simp [f, v, i.isLt]

-- Isolate the last trace in the Newton sum. The remaining terms use earlier coordinates only.
private theorem newton (A : Mat K n) (i : ℕ) :
    coeff A (i + 1) * (i + 1 : K) + tr A i =
      -∑ h ∈ Finset.range i, coeff A (h + 1) * tr A (i - (h + 1)) := by
  have h := A.coeff_charpolyRev_succ_mul_eq_neg_sum i
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  have hc : coeff A 0 = 1 := by
    rw [coeff, ← reverse_charpoly, coeff_zero_reverse]; exact A.charpoly_monic
  change coeff A (i + 1) * _ = -((∑ h ∈ Finset.range i, coeff A (h + 1) * tr A (i - (h + 1))) +
    coeff A 0 * tr A (i - 0)) at h
  rw [hc, one_mul, Nat.sub_zero, neg_add] at h
  exact eq_sub_iff_add_eq.mp (by simpa [sub_eq_add_neg] using h)

private theorem step {A B : Mat K n} (j : ℕ)
    (h : ∀ u < j, coeff A (u + 1) = coeff B (u + 1) ∧ tr A u = tr B u) :
    coeff A (j + 1) * (j + 1 : K) + tr A j = coeff B (j + 1) * (j + 1 : K) + tr B j := by
  rw [newton, newton]; congr 1
  apply Finset.sum_congr rfl; intro u hu
  have hlt := Finset.mem_range.mp hu
  rw [(h u hlt).1, (h (j - (u + 1)) (by omega)).2]

private abbrev pick (p k i : ℕ) := i < k ∧ ¬ p ∣ i + 1
private noncomputable abbrev mixed (p k : ℕ) (A : Mat K n) (r : ℕ) :=
  fun i : Fin r => if pick p k i.val then tr A i.val else coeff A (i.val + 1)

private theorem recover (p k : ℕ) [CharP K p] {A B : Mat K n}
    (h : mixed p k A r = mixed p k B r) (j : ℕ) (hj : j < r) :
    coeff A (j + 1) = coeff B (j + 1) ∧ tr A j = tr B j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he := step (A := A) (B := B) j (fun u hu => ih u hu (hu.trans hj))
    have hv := congrFun h (⟨j, hj⟩ : Fin r)
    change (if pick p k j then tr A j else coeff A (j + 1)) =
      (if pick p k j then tr B j else coeff B (j + 1)) at hv
    by_cases hsel : pick p k j
    · have ht : tr A j = tr B j := by simpa only [ite_eq_left hsel] using hv
      rw [ht, add_left_inj] at he
      have hn : ((j + 1 : ℕ) : K) ≠ 0 := fun h0 => hsel.2 ((CharP.cast_eq_zero_iff K p _).mp h0)
      have hne : ((j : K) + 1) ≠ 0 := by simpa only [Nat.cast_succ] using hn
      exact ⟨mul_right_cancel₀ hne he, ht⟩
    · have hc : coeff A (j + 1) = coeff B (j + 1) := by simpa only [ite_eq_right hsel] using hv
      rw [hc, add_right_inj] at he; exact ⟨hc, he⟩

private theorem sameTraces {A B : Mat K n} (hc : topVec A r = topVec B r) (j : ℕ) (hj : j < r) :
    tr A j = tr B j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he := step (A := A) (B := B) j fun u hu =>
      ⟨congrFun hc ⟨u, hu.trans hj⟩, ih u hu (hu.trans hj)⟩
    have hat : coeff A (j + 1) = coeff B (j + 1) := congrFun hc ⟨j, hj⟩
    rwa [hat, add_right_inj] at he

private noncomputable abbrev rep (hr : r ≤ n) (v : Fin r → K) := (realizeVec hr v).choose
private theorem rep_top (hr : r ≤ n) (v : Fin r → K) : topVec (rep hr v) r = v :=
  (realizeVec hr v).choose_spec

private noncomputable def transform [Finite K] (p k : ℕ) [CharP K p] (hr : r ≤ n) :
    (Fin r → K) ≃ (Fin r → K) := by
  let F (v : Fin r → K) := mixed p k (rep hr v) r
  have inj : Function.Injective F := by
    intro v w h; rw [← rep_top hr v, ← rep_top hr w]
    exact funext fun i => (recover p k h i.val i.isLt).1
  exact Equiv.ofBijective F ((Finite.injective_iff_bijective).mp inj)

private abbrev Matches (p k : ℕ) (a : ℕ → K) (A : Mat K n) :=
  ∀ j : ℕ, j < k → ¬ p ∣ j + 1 → tr A j = a (j + 1)

private theorem accepted [Finite K] (p k : ℕ) [CharP K p] (hr : r ≤ n) (hk : k ≤ r)
    (a : ℕ → K) (v : Fin r → K) :
    (∃ A : Mat K n, topVec A r = v ∧ Matches p k a A) ↔
    ∀ i : Fin r, pick p k i.val → transform p k hr v i = a (i.val + 1) := by
  constructor
  · rintro ⟨A, hA, h⟩ i hi
    change (if pick p k i.val then tr (rep hr v) i.val else _) = _
    rw [ite_eq_left hi, sameTraces ((rep_top hr v).trans hA.symm) i.val i.isLt]
    exact h _ hi.1 hi.2
  · intro h; refine ⟨rep hr v, rep_top hr v, fun j hj hp => ?_⟩
    let i : Fin r := ⟨j, lt_of_lt_of_le hj hk⟩
    have h' := h i ⟨hj, hp⟩
    change (if pick p k j then tr (rep hr v) j else _) = _ at h'
    rwa [ite_eq_left (show pick p k j from ⟨hj, hp⟩)] at h'

private abbrev Good (K : Type*) [Field K] (p n k r : ℕ) (a : ℕ → K) :=
  {v : Fin r → K // ∃ A : Mat K n, topVec A r = v ∧ Matches p k a A}

private noncomputable def freeEquiv [Finite K] (p : ℕ) [CharP K p] {k : ℕ}
    (hr : r ≤ n) (hk : k ≤ r) (a : ℕ → K) : Good K p n k r a ≃
      ({i : Fin r // ¬ pick p k i.val} → K) := by
  classical
  let T := transform (K := K) p k hr
  let extend (b : {i : Fin r // ¬ pick p k i.val} → K) (i : Fin r) :=
    if h : pick p k i.val then a (i.val + 1) else b ⟨i, h⟩
  have unchanged (v : Fin r → K) (i : Fin r) (h : ¬ pick p k i.val) : T v i = v i := by
    change (if pick p k i.val then _ else _) = _; rw [ite_eq_right h]
    exact congrFun (rep_top hr v) i
  refine {
    toFun v := fun i => v.val i.val
    invFun b := ⟨T.symm (extend b), (accepted p k hr hk a _).mpr fun i hi => ?_⟩
    left_inv v := Subtype.ext (T.injective ?_)
    right_inv b := funext fun i => ?_ }
  · change T (T.symm _) i = _; rw [T.apply_symm_apply]; simp [extend, hi]
  · rw [T.apply_symm_apply]; funext i; by_cases h : pick p k i.val
    · exact (dite_eq_left h).trans ((accepted p k hr hk a v.val).mp v.prop i h).symm
    · exact (dite_eq_right h).trans (unchanged v.val i h).symm
  · change T.symm (extend b) i.val = b i
    rw [← unchanged (T.symm (extend b)) i.val i.prop, T.apply_symm_apply]; simp [extend, i.prop]

private theorem free_count (p : ℕ) {k r : ℕ} (hk : k ≤ r) :
    Nat.card {i : Fin r // ¬ pick p k i.val} = r - k + k / p := by
  classical
  let P := (Finset.range k).filter fun j => ¬ p ∣ j + 1
  let e : {i : Fin r // pick p k i.val} ≃ P := {
    toFun i := ⟨i.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.prop.1, i.prop.2⟩⟩
    invFun j := by
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp j.prop
      exact ⟨⟨j.val, (Finset.mem_range.mp h).trans_le hk⟩, Finset.mem_range.mp h, h'⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hc := Nat.card_congr e
  rw [Nat.card_eq_finsetCard] at hc
  have h1 := (Finset.range k).card_filter_add_card_filter_not (fun j => p ∣ j + 1)
  rw [Nat.card_multiples, Finset.card_range] at h1
  have h2 := (Finset.univ : Finset (Fin r)).card_filter_add_card_filter_not
    (fun i => pick p k i.val)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  change k / p + P.card = k at h1; omega

private theorem good_card [Finite K] (p : ℕ) [CharP K p] {k : ℕ}
    (hr : r ≤ n) (hk : k ≤ r) (a : ℕ → K) : Nat.card (Good K p n k r a) =
      Nat.card K ^ (r - k + k / p) := by
  rw [Nat.card_congr (freeEquiv p hr hk a), Nat.card_fun, free_count p hk]

private theorem leading_eq (A : Mat K n) (hr : r ≤ n) :
    (fun i : Fin r => A.charpoly.coeff (n - (i.val + 1))) = topVec A r :=
  funext fun i => (coeff_eq A (i.isLt.trans_le hr)).symm

private abbrev Polys (K : Type*) [Field K] (p n k : ℕ) (a : ℕ → K) :=
  {f : K[X] // ∃ A : Mat K n, A.charpoly = f ∧ Matches p k a A}

private noncomputable def polysEquiv (p n k : ℕ) (a : ℕ → K) : Polys K p n k a ≃
    Good K p n k n a := by
  let e := vectorEquiv K n
  let v (A : Mat K n) : Mon K n := ⟨A.charpoly, A.charpoly_monic, by simp⟩
  have h (A : Mat K n) : e (v A) = topVec A n := funext fun i =>
    (vector_apply (v A) i).trans (coeff_eq A i.isLt).symm
  let mon (f : Polys K p n k a) : Mon K n := ⟨f.val, by
    obtain ⟨A, he, _⟩ := f.prop; rw [← he]; exact (v A).prop⟩
  refine {
    toFun f := ⟨e (mon f), ?_⟩
    invFun c := ⟨(e.symm c.val).val, ?_⟩
    left_inv f := Subtype.ext (congrArg (fun x : Mon K n => x.val) (e.symm_apply_apply (mon f)))
    right_inv c := Subtype.ext (e.apply_symm_apply c.val) }
  · obtain ⟨A, he, hm⟩ := f.prop
    exact ⟨A, (h A).symm.trans (congrArg e (Subtype.ext he)), hm⟩
  · obtain ⟨A, he, hm⟩ := c.prop
    exact ⟨A, congrArg Subtype.val (e.eq_symm_apply.mpr ((h A).trans he)), hm⟩

end Matrix.TraceFiber

namespace Matrix

open Polynomial TraceFiber

/-- **Characteristic coefficient prefixes with prescribed power traces.** Over a field of order
$q$ and characteristic $p>0$, prescribe $\operatorname{tr}(A^i)=a_i$ for $1\le i\le k\le n$
with $p\nmid i$. Let $S$ be the set of first $k$ nonleading coefficient tuples of characteristic
polynomials of matching $n\times n$ matrices. For every prescription, restriction to indices
$p,2p,\ldots,p\lfloor k/p\rfloor$ bijects $S$ with the set of arbitrary values at those indices.
In particular $|S|=q^{\lfloor k/p\rfloor}$; there is no consistency condition on the prescribed
traces. In the tuple, the zero-based position $j$ records the coefficient of $X^{n-(j+1)}$.

Source: O. Gorodetsky and B. Rodgers, *Traces of powers of matrices over finite fields*,
Transactions of the American Mathematical Society 374 (2021), 4579–4638,
[DOI](https://doi.org/10.1090/tran/8337), read in
[arXiv:1909.03666v2](https://arxiv.org/pdf/1909.03666v2#page=7), Lemma 2.1 and (2.6), p. 7.
The authors express the fibers as disjoint short intervals and identify the free coefficients
in the proof. The empty-prefix case is proved here. -/
public theorem charpoly_prefix_powerTrace_fiber (K : Type*) [Field K] [Finite K] (p : ℕ)
    [CharP K p] {n k : ℕ} (hk : k ≤ n) (a : ℕ → K) :
    let S := {c : Fin k → K // ∃ A : Matrix (Fin n) (Fin n) K,
      (fun j : Fin k => A.charpoly.coeff (n - (j.val + 1))) = c ∧
      ∀ j < k, ¬ p ∣ j + 1 → (A ^ (j + 1)).trace = a (j + 1)}
    Function.Bijective (fun c : S => fun j : {j : Fin k // p ∣ j.val + 1} => c.val j.val) ∧
      Nat.card S = Nat.card K ^ (k / p) := by
  dsimp only
  let S := {c : Fin k → K // ∃ A : Mat K n,
    (fun j : Fin k => A.charpoly.coeff (n - (j.val + 1))) = c ∧ Matches p k a A}
  let L : S ≃ Good K p n k k a := Equiv.subtypeEquivRight fun v =>
    exists_congr (fun A => by rw [leading_eq A hk])
  let E := freeEquiv (K := K) p hk (le_refl k) a
  let I : {j : Fin k // p ∣ j.val + 1} ≃ {j : Fin k // ¬ pick p k j.val} :=
    Equiv.subtypeEquivRight fun j => by simp [pick, j.isLt]
  constructor
  · exact ((L.trans E).trans (Equiv.arrowCongr I.symm (Equiv.refl K))).bijective
  · exact (Nat.card_congr L).trans (by
      simpa only [Nat.sub_self, Nat.zero_add] using good_card p hk (le_refl k) a)

/-- **Number of characteristic polynomials with prescribed power traces.** Let $K$ be a finite
field of order $q$ and characteristic $p>0$. Among $n\times n$ matrices, prescribing
$\operatorname{tr}(A^i)=a_i$ at all $1\le i\le k\le n$ not divisible by $p$ leaves exactly
$q^{n-k+\lfloor k/p\rfloor}$ distinct characteristic polynomials. This counts polynomials, not
matrices, and holds for every prescription.

Source: O. Gorodetsky and B. Rodgers, *Traces of powers of matrices over finite fields*,
Transactions of the American Mathematical Society 374 (2021), 4579–4638,
[DOI](https://doi.org/10.1090/tran/8337), read in
[arXiv:1909.03666v2](https://arxiv.org/pdf/1909.03666v2#page=7), Lemma 2.1 and (2.6), p. 7.
The authors count the allowed coefficient prefixes. The count of distinct characteristic
polynomials, including the empty-prefix case, is derived here. -/
public theorem natCard_charpoly_of_prescribed_powerTraces (K : Type*) [Field K] [Finite K] (p : ℕ)
    [CharP K p] {n k : ℕ} (hk : k ≤ n) (a : ℕ → K) :
    Nat.card {f : K[X] // ∃ A : Matrix (Fin n) (Fin n) K, A.charpoly = f ∧
      ∀ j < k, ¬ p ∣ j + 1 → (A ^ (j + 1)).trace = a (j + 1)} = Nat.card K ^ (n - k + k / p) := by
  exact (Nat.card_congr (polysEquiv p n k a)).trans (good_card p (le_refl n) hk a)

end Matrix
