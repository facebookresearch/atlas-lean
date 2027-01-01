/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: rational Gram–Schmidt vectors and Babai's sweep
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.RatArith
public import CSLibExt.Algorithms.NumericalLinearAlgebra.BabaiNearestPlane
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Integer linear programming in fixed dimension: rational Gram–Schmidt vectors and Babai's sweep

Rational vectors are given by lists of encoded rationals, and `qe N` is the vector of `ℝᴺ` that a
list stands for. This module computes the Gram–Schmidt vectors of `N` rational vectors (`gsQ`,
`qe_gsQ`) and the integer coefficients of Babai's nearest-plane point (`babSweep`, `babSweep_spec`),
in polynomial time for every fixed `N` (`isPolyTime_gsQ`, `isPolyTime_babSweep`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MetaMathlibExt.BitstringEncoding InnerProductSpace Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Rational vectors -/

/-- **Real vector of a rational vector.** For a natural number $N$ and a list $w$ of encoded
rationals, the vector of the Euclidean space $\mathbb{R}^N$ whose coordinate $i$ is the number that
entry $i$ of $w$ encodes, and $0$ past the end of $w$. -/
noncomputable def qe (N : ℕ) (w : List RatEnc) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => (toRat (qg w i) : ℝ))

/-- **Inner product of rational vectors.** For a natural number $N$ and two lists $w, v$ of encoded
rationals, the inner product of the real vectors `qe N w` and `qe N v` is the number that
`ratDot N (w, v)` encodes. -/
theorem inner_qe (N : ℕ) (w v : List RatEnc) :
    ⟪qe N w, qe N v⟫ = (toRat (ratDot N (w, v)) : ℝ) := by
  rw [toRat_ratDot, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  simp [qe, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

-- The difference of two rational vectors.
private def vsub (N : ℕ) (p : List RatEnc × List RatEnc) : List RatEnc :=
  (List.range N).map fun i => ratEncSub (qg p.1 i) (qg p.2 i)

-- The product of a rational number and a rational vector.
private def vsmul (N : ℕ) (p : RatEnc × List RatEnc) : List RatEnc :=
  (List.range N).map fun i => ratEncMul p.1 (qg p.2 i)

private theorem qe_vsub (N : ℕ) (p : List RatEnc × List RatEnc) :
    qe N (vsub N p) = qe N p.1 - qe N p.2 := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  change (toRat (qg (vsub N p) i) : ℝ) = toRat (qg p.1 i) - toRat (qg p.2 i)
  rw [vsub, qg_range_map i.isLt, toRat_ratEncSub]
  push_cast
  rfl

private theorem qe_vsmul (N : ℕ) (p : RatEnc × List RatEnc) :
    qe N (vsmul N p) = (toRat p.1 : ℝ) • qe N p.2 := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change (toRat (qg (vsmul N p) i) : ℝ) = toRat p.1 * toRat (qg p.2 i)
  rw [vsmul, qg_range_map i.isLt, toRat_ratEncMul]
  push_cast
  rfl

private theorem isPolyTime_vsub (N : ℕ) : IsPolyTime (vsub N) :=
  (PolyRaw.map_const _ fun i _ => exists_raw (comp2 (fst.comp (isPolyTime_qg i))
    (snd.comp (isPolyTime_qg i)) isPolyTime_ratEncSub)).isPolyTime

private theorem isPolyTime_vsmul (N : ℕ) : IsPolyTime (vsmul N) :=
  (PolyRaw.map_const _ fun i _ => exists_raw (comp2 fst (snd.comp (isPolyTime_qg i))
    isPolyTime_ratEncMul)).isPolyTime

/-! ### Folds over a fixed list of indices -/

section FixedFold

variable {ι α σ : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding σ]

-- A left fold over a fixed list is polynomial-time when its initial value and every step are,
-- whatever the dependence of the step on the index. The bounded folds of the library need one
-- polynomial-time step for all indices.
private theorem foldl_const (F : ι → α → σ → σ)
    (hF : ∀ i, IsPolyTime fun p : α × σ => F i p.1 p.2) (is : List ι) : ∀ {init : α → σ},
      IsPolyTime init → IsPolyTime fun a => is.foldl (fun s i => F i a s) (init a) := by
  induction is with
  | nil => exact fun h => h
  | cons i is ih => exact fun h => ih (comp2 polyId h (hF i))

-- The same for a right fold.
private theorem foldr_const (F : ι → α → σ → σ)
    (hF : ∀ i, IsPolyTime fun p : α × σ => F i p.1 p.2) (is : List ι) {init : α → σ}
    (hinit : IsPolyTime init) : IsPolyTime fun a => is.foldr (fun i s => F i a s) (init a) := by
  induction is with
  | nil => exact hinit
  | cons i is ih => exact comp2 polyId ih (hF i)

end FixedFold

/-! ### Gram–Schmidt vectors -/

-- The Gram–Schmidt vector at `k`, from the vectors `q.1` and the first `k` Gram–Schmidt vectors
-- `q.2`: `b_k` minus its projections on them.
private def gsNext (N k : ℕ) (q : List (List RatEnc) × List (List RatEnc)) : List RatEnc :=
  (List.range k).foldl (fun acc i => vsub N (acc, vsmul N (ratDiv (ratDot N (qgv q.2 i, qgv q.1 k))
    (ratDot N (qgv q.2 i, qgv q.2 i)), qgv q.2 i))) (qgv q.1 k)

/-- **Rational Gram–Schmidt vectors.** For natural numbers $N$ and $m$ and a list of rational
vectors $b_0, b_1, \dots$, the list of the $m$ rational vectors $v_0, \dots, v_{m-1}$ defined by
$v_k = b_k - \sum_{i < k} \frac{v_i \cdot b_k}{v_i \cdot v_i} v_i$, where dot products and vectors
are taken over the first $N$ coordinates, missing entries count as $0$, and a quotient by $0$ is
$0$. -/
@[no_expose] def gsQ (N : ℕ) : ℕ → List (List RatEnc) → List (List RatEnc)
  | 0, _ => []
  | m + 1, bs => gsQ N m bs ++ [gsNext N m (bs, gsQ N m bs)]

private theorem isPolyTime_gsNext (N k : ℕ) : IsPolyTime (gsNext N k) := by
  have hF : ∀ i, IsPolyTime (fun p : (List (List RatEnc) × List (List RatEnc)) × List RatEnc =>
      vsub N (p.2, vsmul N (ratDiv (ratDot N (qgv p.1.2 i, qgv p.1.1 k))
        (ratDot N (qgv p.1.2 i, qgv p.1.2 i)), qgv p.1.2 i))) := by
    intro i
    have hv : IsPolyTime (fun p : (List (List RatEnc) × List (List RatEnc)) × List RatEnc =>
        qgv p.1.2 i) := (fst.comp snd).comp (isPolyTime_qgv i)
    have hb : IsPolyTime (fun p : (List (List RatEnc) × List (List RatEnc)) × List RatEnc =>
        qgv p.1.1 k) := (fst.comp fst).comp (isPolyTime_qgv k)
    exact comp2 snd (comp2 (comp2 (comp2 hv hb (isPolyTime_ratDot N))
      (comp2 hv hv (isPolyTime_ratDot N)) isPolyTime_ratDiv) hv (isPolyTime_vsmul N))
      (isPolyTime_vsub N)
  exact foldl_const (fun i (q : List (List RatEnc) × List (List RatEnc)) acc =>
    vsub N (acc, vsmul N (ratDiv (ratDot N (qgv q.2 i, qgv q.1 k))
      (ratDot N (qgv q.2 i, qgv q.2 i)), qgv q.2 i))) hF _ (fst.comp (isPolyTime_qgv k))

/-- **Rational Gram–Schmidt vectors are polynomial-time.** For fixed natural numbers $N$ and $m$,
the map `gsQ N m` is polynomial-time computable. It sends a list of rational vectors to its first
$m$ Gram–Schmidt vectors over the first $N$ coordinates, where missing vectors and entries count as
$0$. -/
theorem isPolyTime_gsQ (N m : ℕ) : IsPolyTime (gsQ N m) := by
  induction m with
  | zero => exact const []
  | succ m ih =>
    exact polyListAppend ih (comp2 (comp2 polyId ih (isPolyTime_gsNext N m)) (const []) cons)

private theorem length_gsQ (N : ℕ) (bs : List (List RatEnc)) (m : ℕ) : (gsQ N m bs).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [gsQ, ih]

private theorem sum_Iio_fin {N : ℕ} {M : Type*} [AddCommMonoid M] (n : Fin N) (g : ℕ → M) :
    ∑ i ∈ Finset.Iio n, g i.val = ∑ i ∈ Finset.range n.val, g i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
  rfl

private theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

private theorem qe_foldl_sub (N : ℕ) (c : ℕ → RatEnc) (v : ℕ → List RatEnc) :
    ∀ (l : List ℕ) (acc : List RatEnc),
      qe N (l.foldl (fun acc i => vsub N (acc, vsmul N (c i, v i))) acc) =
        qe N acc - (l.map fun i => (toRat (c i) : ℝ) • qe N (v i)).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, qe_foldl_sub N c v l, qe_vsub, qe_vsmul, List.map_cons, List.sum_cons]
    abel

/-- **The computed vectors are the Gram–Schmidt vectors.** Let $k < m \le N$ and let
$b_0, b_1, \dots$ be the members of a list of rational vectors, read as empty past its end. Then
member $k$ of `gsQ N m bs`, as a vector of $\mathbb{R}^N$, is the Gram–Schmidt vector at $k$ of the
$N$ vectors of $\mathbb{R}^N$ given by $b_0, \dots, b_{N-1}$. -/
theorem qe_gsQ (N : ℕ) (bs : List (List RatEnc)) : ∀ (m : ℕ) (hm : m ≤ N) (k : ℕ) (hk : k < m),
    qe N (qgv (gsQ N m bs) k) =
      gramSchmidt ℝ (fun j : Fin N => qe N (qgv bs j)) ⟨k, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro hm k hk
    have hlen := length_gsQ N bs m
    by_cases hkm : k < m
    · have : qgv (gsQ N (m + 1) bs) k = qgv (gsQ N m bs) k := by
        simp [qgv, gsQ, List.getElem?_append_left (by omega : k < (gsQ N m bs).length)]
      rw [this, ih (by omega) k hkm]
    · have hkm' : k = m := by omega
      subst hkm'
      have hget : qgv (gsQ N (k + 1) bs) k = gsNext N k (bs, gsQ N k bs) := by
        simp [qgv, gsQ, hlen]
      rw [hget, gsNext, qe_foldl_sub, list_sum_map_range]
      set f := fun j : Fin N => qe N (qgv bs j)
      have h := gramSchmidt_def'' ℝ f ⟨k, by omega⟩
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h
      rw [eq_sub_of_add_eq h.symm]
      congr 1
      set G : ℕ → EuclideanSpace ℝ (Fin N) := fun i => if hi : i < N then
        (⟪gramSchmidt ℝ f ⟨i, hi⟩, f ⟨k, by omega⟩⟫ / ‖gramSchmidt ℝ f ⟨i, hi⟩‖ ^ 2) •
          gramSchmidt ℝ f ⟨i, hi⟩ else 0 with hG
      have hY : ∑ i ∈ Finset.Iio (⟨k, by omega⟩ : Fin N),
          (⟪gramSchmidt ℝ f i, f ⟨k, by omega⟩⟫ / ‖gramSchmidt ℝ f i‖ ^ 2) • gramSchmidt ℝ f i =
          ∑ i ∈ Finset.Iio (⟨k, by omega⟩ : Fin N), G i.val :=
        Finset.sum_congr rfl fun i _ => by simp [hG, i.isLt]
      rw [hY, sum_Iio_fin]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hiN : i < N := by omega
      rw [hG]
      simp only [hiN, ↓reduceDIte]
      rw [toRat_ratDiv, Rat.cast_div, ← inner_qe, ← inner_qe, ih (by omega) i hik,
        real_inner_self_eq_norm_sq]

/-! ### Babai's nearest-plane sweep -/

-- The data of the sweep: the vectors, their Gram–Schmidt vectors, and the state (residual and
-- coefficients).
private abbrev BabState :=
  (List (List RatEnc) × List (List RatEnc)) × (List RatEnc × List (ℕ × Bool))

-- The coefficient at step `j`: the residual's coordinate along the Gram–Schmidt vector `j`,
-- rounded.
private def babC (N j : ℕ) (q : BabState) : ℕ × Bool :=
  encodeIntILP (round (toRat (ratDiv (ratDot N (q.2.1, qgv q.1.2 j))
    (ratDot N (qgv q.1.2 j, qgv q.1.2 j)))))

-- One step of the sweep: subtract the rounded multiple of vector `j` and record the coefficient at
-- position `j`, if there is one.
private def babStep (N j : ℕ) (q : BabState) : List RatEnc × List (ℕ × Bool) :=
  (vsub N (q.2.1, vsmul N (ratOfInt (babC N j q), qgv q.1.1 j)), q.2.2.set j (babC N j q))

/-- **Babai's nearest-plane sweep.** For natural numbers $N$ and $k$, two lists of rational vectors
with members $b_j$ and $v_j$, and a rational vector $t$: start from the residual $r = t$ and the
zero coefficient vector of length $N$, and for $j = k - 1, \dots, 0$ in this order let $c$ be the
integer nearest to $(r \cdot v_j) / (v_j \cdot v_j)$, halves being rounded up, record $c$ as
coefficient $j$ (if $j < N$) and replace $r$ by $r - c b_j$. The value is the pair of the last
residual and the coefficient vector. Dot products and vectors are taken over the first $N$
coordinates, and a quotient by $0$ is $0$. -/
@[no_expose] def babSweep (N k : ℕ) (q : (List (List RatEnc) × List (List RatEnc)) × List RatEnc) :
    List RatEnc × List (ℕ × Bool) :=
  (List.range k).foldr (fun j s => babStep N j (q.1, s)) (q.2, List.replicate N (0, true))

private theorem isPolyTime_babC (N j : ℕ) : IsPolyTime (babC N j) := by
  have hv : IsPolyTime (fun q : BabState => qgv q.1.2 j) := (fst.comp snd).comp (isPolyTime_qgv j)
  have hr : IsPolyTime (fun q : BabState => q.2.1) := snd.comp fst
  exact ((comp2 (comp2 hr hv (isPolyTime_ratDot N)) (comp2 hv hv (isPolyTime_ratDot N))
    isPolyTime_ratDiv).comp isPolyTime_round_toRat).comp isPolyTime_encodeIntILP

private theorem isPolyTime_babStep (N j : ℕ) : IsPolyTime (babStep N j) := by
  have hr : IsPolyTime (fun q : BabState => q.2.1) := snd.comp fst
  have hb : IsPolyTime (fun q : BabState => qgv q.1.1 j) := (fst.comp fst).comp (isPolyTime_qgv j)
  have hk : IsPolyTime (fun q : BabState => q.2.2) := snd.comp snd
  exact pair (comp2 hr (comp2 ((isPolyTime_babC N j).comp isPolyTime_ratOfInt) hb
      (isPolyTime_vsmul N)) (isPolyTime_vsub N))
    (listSet hk (const j) (isPolyTime_babC N j))

/-- **Babai's sweep is polynomial-time.** For fixed natural numbers $N$ and $k$, the map
`babSweep N k`, which sends two lists of rational vectors and a rational target to the residual and
the integer coefficients of Babai's nearest-plane sweep, is polynomial-time computable. -/
theorem isPolyTime_babSweep (N k : ℕ) : IsPolyTime (babSweep N k) := by
  have hinit : IsPolyTime (fun q : (List (List RatEnc) × List (List RatEnc)) × List RatEnc =>
      (q.2, List.replicate N ((0 : ℕ), true))) :=
    pair snd (const (List.replicate N ((0 : ℕ), true)))
  have hF : ∀ j, IsPolyTime (fun p : ((List (List RatEnc) × List (List RatEnc)) × List RatEnc) ×
      (List RatEnc × List (ℕ × Bool)) => babStep N j (p.1.1, p.2)) := by
    intro j
    have h1 : IsPolyTime (fun p : ((List (List RatEnc) × List (List RatEnc)) × List RatEnc) ×
        (List RatEnc × List (ℕ × Bool)) => ((p.1.1, p.2) : BabState)) :=
      pair (fst.comp fst) snd
    exact h1.comp (isPolyTime_babStep N j)
  exact foldr_const (α := (List (List RatEnc) × List (List RatEnc)) × List RatEnc)
    (σ := List RatEnc × List (ℕ × Bool))
    (fun (j : ℕ) (q : (List (List RatEnc) × List (List RatEnc)) × List RatEnc)
      (s : List RatEnc × List (ℕ × Bool)) => babStep N j (q.1, s)) hF (List.range k) hinit

private theorem rowEnt_set {κ : List (ℕ × Bool)} {j : ℕ} (hj : j < κ.length) (c : ℕ × Bool)
    (l : ℕ) :
    rowEnt (κ.set j c) l = if l = j then decodeIntILP c else rowEnt κ l := by
  unfold rowEnt
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : j = l
  · subst h
    simp [hj]
  · simp [h, Ne.symm h]

private theorem babSweep_inv {N k : ℕ} (hk : k ≤ N) (bs vs : List (List RatEnc)) (t : List RatEnc)
    (hvs : ∀ j (hj : j < k), qe N (qgv vs j) =
      gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) ⟨j, hj⟩) :
    ∀ l' : List (Fin k), l'.Nodup →
      let s := (l'.map Fin.val).foldr (fun j s => babStep N j ((bs, vs), s))
        (t, List.replicate N (0, true))
      s.2.length = N ∧ (∀ l : ℕ, (∀ j ∈ l', j.val ≠ l) → rowEnt s.2 l = 0) ∧
      qe N s.1 = l'.foldr (fun j r => r - (round (⟪r, gramSchmidt ℝ
          (fun i : Fin k => qe N (qgv bs i)) j⟫ / ⟪gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i))
          j, gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) j⟫) : ℝ) • qe N (qgv bs j))
        (qe N t) ∧
      qe N t - qe N s.1 = ∑ l ∈ Finset.range N, (rowEnt s.2 l : ℝ) • qe N (qgv bs l) := by
  intro l'
  induction l' with
  | nil =>
    intro _
    have hz : ∀ l, rowEnt (List.replicate N ((0 : ℕ), true)) l = 0 := by
      intro l
      simp only [rowEnt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp [decodeIntILP]
    simp only [List.map_nil, List.foldr_nil]
    refine ⟨by simp, fun l _ => hz l, by trivial, ?_⟩
    rw [sub_self]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [hz l, Int.cast_zero, zero_smul]
  | cons j l'' ih =>
    intro hnd
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨h1, h2, h3, h4⟩ := ih hnd'
    simp only [List.map_cons, List.foldr_cons]
    set s := (l''.map Fin.val).foldr (fun j s => babStep N j ((bs, vs), s))
      (t, List.replicate N (0, true)) with hs
    have hjN : j.val < N := lt_of_lt_of_le j.isLt hk
    have hjlen : j.val < s.2.length := by rw [h1]; exact hjN
    have hc : (toRat (ratOfInt (babC N j.val ((bs, vs), s))) : ℝ) =
        (round (⟪qe N s.1, gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) j⟫ /
          ⟪gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) j,
            gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) j⟫) : ℝ) := by
      rw [toRat_ratOfInt, babC, decode_encodeIntILP, toRat_ratDiv, ← hvs j.val j.isLt]
      have e1 := inner_qe N s.1 (qgv vs j.val)
      have e2 := inner_qe N (qgv vs j.val) (qgv vs j.val)
      rw [e1, e2, ← Rat.cast_div, Rat.round_cast]
      push_cast
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [babStep, h1]
    · intro l hl
      have hlj : l ≠ j.val := fun e => hl j List.mem_cons_self (e.symm)
      simp only [babStep]
      rw [rowEnt_set hjlen, ite_eq_right hlj]
      exact h2 l fun j' hj' => hl j' (List.mem_cons_of_mem j hj')
    · simp only [babStep]
      rw [qe_vsub, qe_vsmul, hc, h3]
    · simp only [babStep]
      rw [qe_vsub, qe_vsmul]
      have hkvj : rowEnt s.2 j.val = 0 := h2 j.val fun j' hj' e => hj (by
        have : j' = j := Fin.ext e
        rw [← this]; exact hj')
      have hsplit : ∑ l ∈ Finset.range N,
          (rowEnt (s.2.set j.val (babC N j.val ((bs, vs), s))) l : ℝ) •
          qe N (qgv bs l) = ∑ l ∈ Finset.range N, (rowEnt s.2 l : ℝ) • qe N (qgv bs l) +
            (decodeIntILP (babC N j.val ((bs, vs), s)) : ℝ) • qe N (qgv bs j.val) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hjN),
          ← Finset.add_sum_erase (Finset.range N) (fun l => (rowEnt s.2 l : ℝ) • qe N (qgv bs l))
            (Finset.mem_range.mpr hjN), rowEnt_set hjlen, ite_eq_left rfl, hkvj]
        have hrest : ∑ l ∈ (Finset.range N).erase j.val,
            (rowEnt (s.2.set j.val (babC N j.val ((bs, vs), s))) l : ℝ) • qe N (qgv bs l) =
            ∑ l ∈ (Finset.range N).erase j.val, (rowEnt s.2 l : ℝ) • qe N (qgv bs l) :=
          Finset.sum_congr rfl fun l hl => by
            rw [rowEnt_set hjlen, ite_eq_right (Finset.ne_of_mem_erase hl)]
        rw [hrest]
        simp only [Int.cast_zero, zero_smul, zero_add]
        abel
      rw [hsplit, toRat_ratOfInt, ← h4]
      abel

/-- **Babai's sweep computes the nearest-plane point.** Let $k \le N$, let $b_0, b_1, \dots$ and
$v_0, v_1, \dots$ be the vectors of $\mathbb{R}^N$ given by the members of two lists of rational
vectors, such that $v_0, \dots, v_{k-1}$ are the Gram–Schmidt vectors of $b_0, \dots, b_{k-1}$, and
let $t$ be a rational vector. Then the coefficient vector $\kappa$ that `babSweep N k` computes for
these data has length $N$ and $\kappa_l = 0$ for every $l \ge k$, and Babai's nearest-plane point of
the vector of $\mathbb{R}^N$ given by $t$ for the vectors $b_0, \dots, b_{k-1}$ is
$\sum_{l < N} \kappa_l b_l$. -/
theorem babSweep_spec {N k : ℕ} (hk : k ≤ N) (bs vs : List (List RatEnc)) (t : List RatEnc)
    (hvs : ∀ j (hj : j < k), qe N (qgv vs j) =
      gramSchmidt ℝ (fun i : Fin k => qe N (qgv bs i)) ⟨j, hj⟩) :
    (∀ l, k ≤ l → rowEnt (babSweep N k ((bs, vs), t)).2 l = 0) ∧
      (babSweep N k ((bs, vs), t)).2.length = N ∧
      Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane
        (fun i : Fin k => qe N (qgv bs i)) (qe N t) =
        ∑ l ∈ Finset.range N, (rowEnt (babSweep N k ((bs, vs), t)).2 l : ℝ) • qe N (qgv bs l) := by
  obtain ⟨h1, h2, h3, h4⟩ := babSweep_inv hk bs vs t hvs (List.finRange k) (List.nodup_finRange k)
  have hsw : babSweep N k ((bs, vs), t) = ((List.finRange k).map Fin.val).foldr
      (fun j s => babStep N j ((bs, vs), s)) (t, List.replicate N (0, true)) := by
    rw [List.map_coe_finRange_eq_range]
    rfl
  rw [hsw]
  refine ⟨fun l hl => h2 l fun j _ e => by have := j.isLt; omega, h1, ?_⟩
  rw [← h4]
  unfold Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane
  rw [h3]

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
