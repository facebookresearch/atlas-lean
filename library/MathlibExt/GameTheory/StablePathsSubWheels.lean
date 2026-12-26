/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.StablePaths
import Mathlib.Tactic

/-!
# Minimal sub-wheels of dispute wheels

Suppressing an index of a dispute wheel removes that pivot and its spoke and joins the two
rims around it into one. Suppressions that give dispute wheels again produce the sub-wheels of
a wheel, and a wheel is minimal when no detour along two rims is permitted and preferred to the
detour along one. Every dispute wheel has a minimal sub-wheel: a wheel that is not minimal
has a pivot whose two-rim detour is permitted and strictly preferred, and suppressing the next
index then gives a smaller dispute wheel. These are the definitions and the lemma of Griffin,
Shepherd and Wilfong, §V.C.

## Main definitions

* `DisputeWheel.suppress`: suppressing the index after `i`, given that the joined rim followed
  by the next spoke is permitted at the pivot `i` and weakly preferred to its spoke.
* `DisputeWheel.IsMinimal`: minimal dispute wheels.
* `DisputeWheel.IsSubWheel`: the sub-wheels of a dispute wheel, obtained by finitely many
  suppressions.

## Main results

* `DisputeWheel.exists_isSubWheel_isMinimal`: every dispute wheel has a minimal sub-wheel.

## Implementation notes

A dispute wheel of size `k + 2` suppressed at the index after `i` has size `k + 1`, and its
pivots are numbered cyclically from the pivot two after `i`: the new index `m` is the old index
`i + 2 + m`, so the old pivot `i` is the new last one, whose rim is the joined one. The source
keeps the order of the remaining pivots from the old index `0`; the two numberings differ by a
rotation.

Suppression is defined only when its result is a dispute wheel: the source suppresses any
index and calls a sub-wheel any dispute wheel obtained by a sequence of suppressions, and the
result is a dispute wheel exactly when the joined rim followed by the next spoke is permitted
and weakly preferred to the spoke at the pivot before the suppressed one, the other pivots
keeping their rims and spokes.

Public helpers: `DisputeWheel.suppressIndex`, `DisputeWheel.suppressRim`,
`DisputeWheel.isMinimal_of_two`, `DisputeWheel.IsSubWheel.trans` and
`DisputeWheel.IsSubWheel.single`.

## References

* Timothy G. Griffin, F. Bruce Shepherd and Gordon Wilfong, "The Stable Paths Problem and
  Interdomain Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243; numbering of
  the authors' version on F. B. Shepherd's homepage (the version read): §V.C, Lemma V.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.StablePaths

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {d : V} {I : Instance G d}

local notation "Route(" I ", " u ")" => {p // p ∈ Instance.permitted I u}

namespace DisputeWheel

/-! ### Transport along equal endpoints -/

private theorem copy_mem_permitted {a b : V} (h : a = b) {p : G.Walk a d}
    (hp : p ∈ I.permitted a) : p.copy h rfl ∈ I.permitted b := by
  subst h
  exact hp

private theorem rank_copy {a b : V} (h : a = b) (p : Route(I, a))
    (hp : p.val.copy h rfl ∈ I.permitted b) : I.rank ⟨p.val.copy h rfl, hp⟩ = I.rank p := by
  subst h
  rfl

private theorem spoke_copy {k : ℕ} [NeZero k] (W : DisputeWheel I k) {x y : Fin k}
    (h : x = y) : (W.spoke x).val.copy (congrArg W.pivot h) rfl = (W.spoke y).val := by
  subst h
  rfl

private theorem rank_congr {a b : V} (h : a = b) {p : G.Walk a d} {q : G.Walk b d}
    (hpq : p.copy h rfl = q) (hp : p ∈ I.permitted a) (hq : q ∈ I.permitted b) :
    I.rank ⟨p, hp⟩ = I.rank ⟨q, hq⟩ := by
  subst h
  subst hpq
  rfl

private theorem rank_spoke_eq {k : ℕ} [NeZero k] (W : DisputeWheel I k) {x y : Fin k}
    (h : x = y) : I.rank (W.spoke x) = I.rank (W.spoke y) := by
  subst h
  rfl

/-! ### The indices after a suppression -/

-- The old index of the new index `m` after suppressing the index after `i` in a wheel of size
-- `k + 2`: `i + 2 + m`.
def suppressIndex {k : ℕ} (i : Fin (k + 2)) (m : Fin (k + 1)) : Fin (k + 2) :=
  i + 1 + 1 + Fin.castSucc m

-- Away from the last new index, the next new index is the next old one.
theorem suppressIndex_add_one {k : ℕ} (i : Fin (k + 2)) {m : Fin (k + 1)}
    (hm : m ≠ Fin.last k) : suppressIndex i (m + 1) = suppressIndex i m + 1 := by
  have hc : Fin.castSucc (m + 1) = Fin.castSucc m + 1 := by
    apply Fin.ext
    rw [Fin.val_castSucc, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hm),
      Fin.val_add_one_of_lt (Fin.castSucc_lt_last m), Fin.val_castSucc]
  rw [suppressIndex, suppressIndex, hc]
  abel

-- The last new index is the old index `i`.
theorem suppressIndex_last {k : ℕ} (i : Fin (k + 2)) : suppressIndex i (Fin.last k) = i := by
  have h1 : Fin.castSucc (Fin.last k) + 1 = Fin.last (k + 1) := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]
    simp
  have h : (1 : Fin (k + 2)) + 1 + Fin.castSucc (Fin.last k) = 0 := by
    calc (1 : Fin (k + 2)) + 1 + Fin.castSucc (Fin.last k)
        = Fin.castSucc (Fin.last k) + 1 + 1 := by abel
      _ = 0 := by rw [h1, Fin.last_add_one]
  rw [suppressIndex, show i + 1 + 1 + Fin.castSucc (Fin.last k) =
    i + (1 + 1 + Fin.castSucc (Fin.last k)) by abel, h, add_zero]

-- The first new index is the old index `i + 2`.
theorem suppressIndex_zero {k : ℕ} (i : Fin (k + 2)) : suppressIndex i 0 = i + 1 + 1 := by
  simp [suppressIndex]

-- The rim at the new index `m`: the old rim, or, at the last new index, the old rims at `i` and
-- `i + 1` joined.
def suppressRim {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2)) (m : Fin (k + 1)) :
    G.Walk (W.pivot (suppressIndex i m)) (W.pivot (suppressIndex i (m + 1))) :=
  if hm : m = Fin.last k then
    ((W.rim i).append (W.rim (i + 1))).copy (by rw [hm, suppressIndex_last])
      (by rw [hm, Fin.last_add_one, suppressIndex_zero])
  else
    (W.rim (suppressIndex i m)).copy rfl (by rw [suppressIndex_add_one i hm])

private theorem suppressRim_last {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2)) :
    W.suppressRim i (Fin.last k) = ((W.rim i).append (W.rim (i + 1))).copy
      (by rw [suppressIndex_last]) (by rw [Fin.last_add_one, suppressIndex_zero]) := by
  simp [suppressRim]

private theorem suppressRim_of_ne {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2))
    {m : Fin (k + 1)} (hm : m ≠ Fin.last k) :
    W.suppressRim i m = (W.rim (suppressIndex i m)).copy rfl
      (by rw [suppressIndex_add_one i hm]) := by
  simp [suppressRim, hm]

-- The splice of the suppressed wheel at the last new index is the joined splice at `i`.
private theorem splice_last {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2)) :
    (W.suppressRim i (Fin.last k)).append (W.spoke (suppressIndex i (Fin.last k + 1))).val =
      (((W.rim i).append (W.rim (i + 1))).append (W.spoke (i + 1 + 1)).val).copy
        (by rw [suppressIndex_last]) rfl := by
  have he : suppressIndex i (Fin.last k + 1) = i + 1 + 1 := by
    rw [Fin.last_add_one, suppressIndex_zero]
  rw [suppressRim_last, ← spoke_copy W he.symm, Walk.append_copy_copy]

-- Away from the last new index, the splice of the suppressed wheel is the old splice.
private theorem splice_of_ne {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2))
    {m : Fin (k + 1)} (hm : m ≠ Fin.last k) :
    (W.suppressRim i m).append (W.spoke (suppressIndex i (m + 1))).val =
      (W.rim (suppressIndex i m)).append (W.spoke (suppressIndex i m + 1)).val := by
  rw [suppressRim_of_ne W i hm, ← spoke_copy W (suppressIndex_add_one i hm).symm,
    Walk.append_copy_copy, Walk.copy_rfl_rfl]

/-- **Suppressing an index of a dispute wheel.** Let $u_0, \dots, u_{k+1}$ with spokes $Q_j$ and
rims $R_j$ (indices modulo $k + 2$) be a dispute wheel of a stable paths problem, and let $i$ be an
index such that the path $R_i R_{i+1} Q_{i+2}$ is permitted at $u_i$ and ranked at $u_i$ at least
as high as $Q_i$. Suppressing the index $i + 1$ gives the dispute wheel of size $k + 1$ whose
pivots are the pivots other than $u_{i+1}$, numbered cyclically from $u_{i+2}$ (the new index $m$
is the old index $i + 2 + m$, so $u_i$ is the last one), with the same spokes, and with the same
rims, except that $R_i$ and $R_{i+1}$ are replaced by the rim $R_i R_{i+1}$ from $u_i$ to $u_{i+2}$.

Source: introduced here, for the suppression of T. G. Griffin, F. B. Shepherd and G. Wilfong,
"The Stable Paths Problem and Interdomain Routing", IEEE/ACM Transactions on Networking 10(2)
(2002), 232–243; numbering of the authors' version on F. B. Shepherd's homepage (the version
read): §V.C, which is defined there for every index of a dispute wheel, with the remaining pivots
in their order from $u_0$. -/
def suppress {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2))
    (hmem : ((W.rim i).append (W.rim (i + 1))).append (W.spoke (i + 1 + 1)).val ∈
      I.permitted (W.pivot i))
    (hrank : I.rank (W.spoke i) ≤ I.rank ⟨_, hmem⟩) : DisputeWheel I (k + 1) where
  pivot m := W.pivot (suppressIndex i m)
  spoke m := W.spoke (suppressIndex i m)
  rim m := W.suppressRim i m
  rim_pos m := by
    by_cases hm : m = Fin.last k
    · subst hm
      rw [suppressRim_last, Walk.length_copy, Walk.length_append]
      have := W.rim_pos i
      omega
    · rw [suppressRim_of_ne W i hm, Walk.length_copy]
      exact W.rim_pos _
  splice_mem m := by
    by_cases hm : m = Fin.last k
    · subst hm
      rw [splice_last]
      exact copy_mem_permitted _ hmem
    · rw [splice_of_ne W i hm]
      exact W.splice_mem _
  rank_le m := by
    by_cases hm : m = Fin.last k
    · subst hm
      have hv : W.pivot i = W.pivot (suppressIndex i (Fin.last k)) := by
        rw [suppressIndex_last]
      calc I.rank (W.spoke (suppressIndex i (Fin.last k)))
          = I.rank (W.spoke i) := rank_spoke_eq W (suppressIndex_last i)
        _ ≤ I.rank ⟨_, hmem⟩ := hrank
        _ = _ := rank_congr hv (splice_last W i).symm hmem _
    · calc I.rank (W.spoke (suppressIndex i m))
          ≤ I.rank ⟨_, W.splice_mem (suppressIndex i m)⟩ := W.rank_le _
        _ = _ := rank_congr rfl (by
          simpa only [Walk.copy_rfl_rfl] using (splice_of_ne W i hm).symm) _ _

/-- **Minimal dispute wheel.** A dispute wheel $u_0, \dots, u_{k-1}$ with spokes $Q_i$ and rims
$R_i$ (indices modulo $k$) of a stable paths problem, with $\lambda^{u}$ the ranking at node $u$, is
minimal if for each $i$ either the path $R_i R_{i+1} Q_{i+2}$ is not permitted at $u_i$ or
$\lambda^{u_i}(R_i R_{i+1} Q_{i+2}) \le \lambda^{u_i}(R_i Q_{i+1})$.

Source: T. G. Griffin, F. B. Shepherd and G. Wilfong, "The Stable Paths Problem and Interdomain
Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243; numbering of the authors'
version on F. B. Shepherd's homepage (the version read): §V.C. -/
def IsMinimal {k : ℕ} [NeZero k] (W : DisputeWheel I k) : Prop :=
  ∀ (i : Fin k) (h : ((W.rim i).append (W.rim (i + 1))).append (W.spoke (i + 1 + 1)).val ∈
      I.permitted (W.pivot i)),
    I.rank ⟨_, h⟩ ≤ I.rank ⟨_, W.splice_mem i⟩

/-- **Sub-wheel.** The sub-wheels of a dispute wheel $W$ of a stable paths problem are the
dispute wheels obtained from $W$ by finitely many suppressions: $W$ itself, and the dispute
wheel obtained from a sub-wheel by suppressing one of its indices, the remaining pivots numbered
cyclically from the one after the suppressed index.

Source: introduced here, for the sub-wheels of T. G. Griffin, F. B. Shepherd and G. Wilfong,
"The Stable Paths Problem and Interdomain Routing", IEEE/ACM Transactions on Networking 10(2)
(2002), 232–243; numbering of the authors' version on F. B. Shepherd's homepage (the version
read): §V.C, which are obtained there by suppressions that keep the remaining pivots in their
order from $u_0$. -/
inductive IsSubWheel {k : ℕ} [NeZero k] (W : DisputeWheel I k) :
    ∀ {k' : ℕ} [NeZero k'], DisputeWheel I k' → Prop
  | refl : IsSubWheel W W
  | suppress {k' : ℕ} {W' : DisputeWheel I (k' + 2)} (h : IsSubWheel W W') (i : Fin (k' + 2))
      (hmem : ((W'.rim i).append (W'.rim (i + 1))).append (W'.spoke (i + 1 + 1)).val ∈
        I.permitted (W'.pivot i))
      (hrank : I.rank (W'.spoke i) ≤ I.rank ⟨_, hmem⟩) :
      IsSubWheel W (W'.suppress i hmem hrank)

-- A suppression is a sub-wheel.
theorem IsSubWheel.single {k : ℕ} (W : DisputeWheel I (k + 2)) (i : Fin (k + 2))
    (hmem : ((W.rim i).append (W.rim (i + 1))).append (W.spoke (i + 1 + 1)).val ∈
      I.permitted (W.pivot i))
    (hrank : I.rank (W.spoke i) ≤ I.rank ⟨_, hmem⟩) : W.IsSubWheel (W.suppress i hmem hrank) :=
  .suppress .refl i hmem hrank

-- A sub-wheel of a sub-wheel is a sub-wheel.
theorem IsSubWheel.trans {k₁ k₂ k₃ : ℕ} [NeZero k₁] [NeZero k₂] [NeZero k₃]
    {W₁ : DisputeWheel I k₁} {W₂ : DisputeWheel I k₂} {W₃ : DisputeWheel I k₃}
    (h₁ : W₁.IsSubWheel W₂) (h₂ : W₂.IsSubWheel W₃) : W₁.IsSubWheel W₃ := by
  induction h₂ with
  | refl => exact h₁
  | suppress _ i hmem hrank ih => exact .suppress ih i hmem hrank

-- A dispute wheel of size two is minimal: `R_i R_{i+1} Q_i` returns to `u_i`.
theorem isMinimal_of_two (W : DisputeWheel I 2) : W.IsMinimal := by
  intro i h
  exfalso
  have hp := (I.isPath_of_mem h).of_append_left
  have hii : i + 1 + 1 = i := by fin_cases i <;> rfl
  have hb : W.pivot (i + 1 + 1) = W.pivot i := congrArg W.pivot hii
  have hnil := ((Walk.isPath_copy _ rfl hb).mpr hp).nil_iff_eq.mpr rfl
  have hlen := hnil.length_eq_zero
  rw [Walk.length_copy, Walk.length_append] at hlen
  have := W.rim_pos i
  omega

/-- **Every dispute wheel contains a minimal sub-wheel.** Every dispute wheel of a stable paths
problem, in the weak form in which each spoke $Q_i$ is ranked at most as high as $R_i Q_{i+1}$ at
its pivot, has a sub-wheel that is minimal.

Source: T. G. Griffin, F. B. Shepherd and G. Wilfong, "The Stable Paths Problem and Interdomain
Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243; numbering of the authors'
version on F. B. Shepherd's homepage (the version read): §V.C, Lemma V.2. -/
theorem exists_isSubWheel_isMinimal {k : ℕ} [NeZero k] (W : DisputeWheel I k) :
    ∃ (k' : ℕ) (_ : NeZero k') (W' : DisputeWheel I k'), W.IsSubWheel W' ∧ W'.IsMinimal := by
  suffices h : ∀ (n k : ℕ) [NeZero k] (W : DisputeWheel I k), k ≤ n →
      ∃ (k' : ℕ) (_ : NeZero k') (W' : DisputeWheel I k'), W.IsSubWheel W' ∧ W'.IsMinimal from
    h k k W le_rfl
  intro n
  induction n with
  | zero =>
    intro k _ W hk
    exact absurd (Nat.le_zero.1 hk) (NeZero.ne k)
  | succ n ih =>
    intro k _ W hk
    by_cases hmin : W.IsMinimal
    · exact ⟨k, inferInstance, W, .refl, hmin⟩
    · simp only [IsMinimal, not_forall, not_le] at hmin
      obtain ⟨i, hmem, hlt⟩ := hmin
      have hk3 : 3 ≤ k := by
        have h2 := W.two_le
        by_contra h3
        obtain rfl : k = 2 := by omega
        exact absurd (isMinimal_of_two W i hmem) (not_le.mpr hlt)
      obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 + 2 := ⟨k - 3, by omega⟩
      have hrank : I.rank (W.spoke i) ≤ I.rank ⟨_, hmem⟩ := (W.rank_le i).trans hlt.le
      obtain ⟨k', inst, W', hsub, hW'⟩ :=
        ih (k₀ + 1 + 1) (W.suppress i hmem hrank) (by omega)
      exact ⟨k', inst, W', (IsSubWheel.single W i hmem hrank).trans hsub, hW'⟩

end DisputeWheel

end MathlibExt.GameTheory.StablePaths
