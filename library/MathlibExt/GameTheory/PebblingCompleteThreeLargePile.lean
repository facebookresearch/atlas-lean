/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.PebblingCompleteThree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Winning from a large pile in triangle pebbling

At total `6 * k - 1`, a pile of size at least `4 * k + 1` permits a winning move to the
smallest pile, except for the known P-position with two piles of size `k - 1`. The proof
uses two invariants for the resulting even position. When the original middle pile can donate, the
sum of their excesses above `k` bounds the number of required reverse replies. If the
middle pile already has at most `k` pebbles, it suffices to track the boosted pile's excess.
In both cases, a move that does not require a reverse reply is covered by the bounded-pile
winning criterion.

The all-N threshold for positive `k` is `6 * k + 1`. The unique P-shape at `6 * k - 1`
constrains the predecessors at the next two totals. Balanced even positions and the
large-source echo invariant supply P-positions below the threshold.

## References

* Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong,
  [*Generalized Impartial Two-player Pebbling Games on K₃ and C₄*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.pdf),
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Lemma 12, pp. 6–8.
  The reply bounds use Lemma 9 (p. 6). The threshold argument follows Theorem 2
  (p. 3; proof on p. 8), using the even-total and echo results from Lemmas 6 and 8
  and the small-largest-pile criterion in Corollary 10.
-/

namespace MetaMathlibExt

open SpragueGrundy

private theorem pebblingStep_comp_perm (k : ℕ) (a : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) :
    pebblingStep k (a ∘ σ) (σ.symm i) (σ.symm j) = pebblingStep k a i j ∘ σ := by
  funext v
  have h (i : Fin 3) : v = σ.symm i ↔ σ v = i :=
    ⟨fun hv => hv ▸ σ.apply_symm_apply i,
      fun hv => σ.injective (hv.trans (σ.apply_symm_apply i).symm)⟩
  simp [pebblingStep, Function.update, h i, h j]

private theorem odd_reply_isN (k e u v w : ℕ) (hk : 0 < k) (he : e + 1 ≤ k)
    (hsum : u + v + w + 2 * e + 1 = 6 * k)
    (hu : u ≤ 4 * k - e) (hv : v ≤ 4 * k - e) (hw : w ≤ 4 * k - e)
    (hsmall : v ≤ 2 * k - (e + 1) ∨ w ≤ 2 * k - (e + 1))
    (σ : Equiv.Perm (Fin 3)) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![u, v, w] ∘ σ) := by
  apply pebbling_completeThree_isN_of_le k (e + 1) hk (by omega) (by omega)
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ]
    simp [Fin.sum_univ_three]
    omega
  · intro i
    obtain ⟨t, rfl⟩ := σ.symm.surjective i
    fin_cases t <;> simp <;> omega
  · rcases hsmall with h | h
    · exact ⟨σ.symm 1, by simpa [Function.comp_def] using h⟩
    · exact ⟨σ.symm 2, by simpa [Function.comp_def] using h⟩

private theorem highMiddle_transport (k : ℕ) {a b : Fin 3 → ℕ} (h : a = b)
    (ha : IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) b := by
  subst b
  exact ha

/-- If moving `k + 1` pebbles off vertex `i` of `p` (which holds at least `k + 1`) and adding
`k` to a different vertex `j` gives `q`, then `q ∘ σ` is a legal move from `p ∘ σ` on the
triangle, for any relabelling `σ` of the vertices. -/
private theorem comp_perm_mem_pebblingMoves {k : ℕ} {p q : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) (hij : i ≠ j) (hi : k + 1 ≤ p i) (h : pebblingStep k p i j = q) :
    q ∘ σ ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k (p ∘ σ) := by
  refine (mem_pebblingMoves _ _ _ _).2
    ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using hi, ?_⟩
  rw [pebblingStep_comp_perm, h]

/-- On the triangle, the stated side-excess bound guarantees a P-position. -/
private theorem pebbling_completeThree_isP_highMiddle (k e x u v : ℕ) (hk : 0 < k)
    (hsum : x + u + v + 2 * e = 6 * k) (hx : x + e ≤ 4 * k)
    (hp : e + (u - k) + (v - k) + 1 ≤ k) (σ : Equiv.Perm (Fin 3)) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![x, u, v] ∘ σ) := by
  have huCap : u + e + 1 ≤ 2 * k := by omega
  have hvCap : v + e + 1 ≤ 2 * k := by omega
  have hxPos : 0 < x := by omega
  refine (isP_iff _ _).2 fun b hb hPb => ?_
  obtain ⟨i, j, hadj, hi, rfl⟩ := (mem_pebblingMoves _ k _ b).1 hb
  have hij := hadj.ne
  clear hadj
  obtain ⟨i, rfl⟩ := σ.symm.surjective i
  obtain ⟨j, rfl⟩ := σ.symm.surjective j
  rw [pebblingStep_comp_perm] at hPb
  fin_cases i <;> fin_cases j <;>
    simp [Function.comp_apply, σ.symm.injective.eq_iff] at hi hij
  · -- First move: x to u.
    have h : pebblingStep k ![x, u, v] 0 1 = ![x - (k + 1), u + k, v] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
  · -- First move: x to v.
    have h : pebblingStep k ![x, u, v] 0 2 = ![x - (k + 1), u, v + k] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · -- First move: u to x. Echo to u.
    have h : pebblingStep k ![x, u, v] 1 0 = ![x + k, u - (k + 1), v] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    apply (isP_iff _ _).1 hPb (![x - 1, u - 1, v] ∘ σ)
    · exact comp_perm_mem_pebblingMoves σ 0 1 (by decide) (by simp; omega)
        (by funext z; fin_cases z <;> simp [pebblingStep] <;> omega)
    · exact pebbling_completeThree_isP_highMiddle k (e + 1) (x - 1) (u - 1) v hk
        (by omega) (by omega) (by omega) σ
  · -- First move: u to v.
    have h : pebblingStep k ![x, u, v] 1 2 = ![x, u - (k + 1), v + k] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · -- First move: v to x. Echo to v.
    have h : pebblingStep k ![x, u, v] 2 0 = ![x + k, u, v - (k + 1)] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    apply (isP_iff _ _).1 hPb (![x - 1, u, v - 1] ∘ σ)
    · exact comp_perm_mem_pebblingMoves σ 0 2 (by decide) (by simp; omega)
        (by funext z; fin_cases z <;> simp [pebblingStep] <;> omega)
    · exact pebbling_completeThree_isP_highMiddle k (e + 1) (x - 1) u (v - 1) hk
        (by omega) (by omega) (by omega) σ
  · -- First move: v to u.
    have h : pebblingStep k ![x, u, v] 2 1 = ![x, u + k, v - (k + 1)] := by
      funext z
      fin_cases z <;> simp [pebblingStep]
    have hPb := highMiddle_transport k (congrArg (fun p : Fin 3 → ℕ => p ∘ σ) h) hPb
    exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
termination_by x
decreasing_by all_goals exact Nat.sub_lt hxPos (by decide)

local macro "small_middle_tuple_step" : tactic => `(tactic|
  (rw [pebblingStep_comp_perm]
   apply congrArg (fun f : Fin 3 → ℕ => f ∘ _)
   funext v
   fin_cases v <;> simp [pebblingStep] <;> omega))

/-- The small-middle invariant for the triangle, in any ordering of the three vertices. -/
private theorem pebbling_completeThree_isP_smallMiddle (k e x y d : ℕ) (hk : 0 < k)
    (hsum : x + y + (k + d) + 2 * e = 6 * k) (hdy : d ≤ y) (hyk : y ≤ k)
    (hb : e + d + 1 ≤ k) (σ : Equiv.Perm (Fin 3)) :
    IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) (![x, y, k + d] ∘ σ) := by
  have cover : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  refine (isP_iff _ _).2 fun b hmove hPb => ?_
  obtain ⟨i, j, hadj, hi, rfl⟩ := (mem_pebblingMoves _ k _ b).1 hmove
  have hne := hadj.ne
  obtain ⟨u, rfl⟩ := σ.symm.surjective i
  obtain ⟨v, rfl⟩ := σ.symm.surjective j
  rcases cover u with rfl | rfl | rfl
  · rcases cover v with rfl | rfl | rfl
    · exact (hne rfl).elim
    · -- x moves to y: the boosted pile supplies the small coordinate.
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 0) (σ.symm 1) =
          (![x - (k + 1), y + k, k + d] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      have hcut : k + 1 ≤ x := by simpa [Function.comp_def] using hi
      exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
        (by omega) (by omega) (by omega) (Or.inr (by omega)) σ hPb
    · -- x moves to the boosted pile: y supplies the small coordinate.
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 0) (σ.symm 2) =
          (![x - (k + 1), y, k + d + k] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      have hcut : k + 1 ≤ x := by simpa [Function.comp_def] using hi
      exact odd_reply_isN k e _ _ _ hk (by omega) (by omega)
        (by omega) (by omega) (by omega) (Or.inl (by omega)) σ hPb
  · have hcut : k + 1 ≤ y := by simpa [Function.comp_def] using hi
    omega
  · have hcut : k + 1 ≤ k + d := by simpa [Function.comp_def] using hi
    have hd : 0 < d := by omega
    rcases cover v with rfl | rfl | rfl
    · -- Echo the move to x, reducing x and d by one.
      have hx : 0 < x := by omega
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 2) (σ.symm 0) =
          (![x + k, y, d - 1] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      let b' : Fin 3 → ℕ := ![x + k, y, d - 1] ∘ σ
      let c : Fin 3 → ℕ := ![x - 1, y, k + (d - 1)] ∘ σ
      have hreply : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k b' := by
        exact comp_perm_mem_pebblingMoves σ 0 2 (by decide) (by simp; omega)
          (by funext z; fin_cases z <;> simp [pebblingStep] <;> omega)
      apply (isP_iff _ _).1 hPb c hreply
      exact pebbling_completeThree_isP_smallMiddle k (e + 1) (x - 1) y (d - 1) hk
        (by omega) (by omega) hyk (by omega) σ
    · -- Echo the move to y, reducing y and d by one.
      have hy : 0 < y := by omega
      have hstep : pebblingStep k (![x, y, k + d] ∘ σ) (σ.symm 2) (σ.symm 1) =
          (![x, y + k, d - 1] ∘ σ) := by small_middle_tuple_step
      rw [hstep] at hPb
      let b' : Fin 3 → ℕ := ![x, y + k, d - 1] ∘ σ
      let c : Fin 3 → ℕ := ![x, y - 1, k + (d - 1)] ∘ σ
      have hreply : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k b' := by
        exact comp_perm_mem_pebblingMoves σ 1 2 (by decide) (by simp; omega)
          (by funext z; fin_cases z <;> simp [pebblingStep] <;> omega)
      apply (isP_iff _ _).1 hPb c hreply
      exact pebbling_completeThree_isP_smallMiddle k (e + 1) x (y - 1) (d - 1) hk
        (by omega) (by omega) (by omega) (by omega) σ
    · exact (hne rfl).elim
termination_by d
decreasing_by all_goals omega

/-- **Pebbling on the triangle: total 6k-1 with a pile of at least 4k+1.** Let $k$ be a positive
integer and consider the $(k+1:k)$-pebbling game on the complete graph $K_3$, where a move removes
$k+1$ pebbles from one vertex and adds $k$ pebbles to another. Every position with $6k - 1$
pebbles in total in which some pile is at least $4k + 1$, other than the positions whose three
piles are $4k + 1$, $k - 1$ and $k - 1$ in some order, is an N-position, that is, not a
P-position.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Lemma 12. -/
public theorem pebbling_completeThree_isN_of_ge_fourKAddOne (k : ℕ) (hk : 0 < k)
    (a : Fin 3 → ℕ) (hsum : ∑ i, a i = 6 * k - 1) (hbig : ∃ i, 4 * k + 1 ≤ a i)
    (hne : ∀ σ : Equiv.Perm (Fin 3), a ≠ ![4 * k + 1, k - 1, k - 1] ∘ σ) :
    ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a := by
  let τ := Tuple.sort a
  let π := (Equiv.swap (0 : Fin 3) 2).trans τ
  let σ := π.symm
  let x := a (τ 2)
  let y := a (τ 1)
  let z := a (τ 0)
  have hzy : z ≤ y := Tuple.monotone_sort a (by decide : (0 : Fin 3) ≤ 1)
  have hx : 4 * k + 1 ≤ x := by
    obtain ⟨i, hi⟩ := hbig
    obtain ⟨j, rfl⟩ := τ.surjective i
    exact hi.trans (Tuple.monotone_sort a (show j ≤ (2 : Fin 3) from Fin.le_last j))
  have ht : x + y + z = 6 * k - 1 := by
    have h := (Equiv.sum_comp τ a).trans hsum
    simp only [Fin.sum_univ_three] at h
    dsimp [x, y, z]
    omega
  have ha : a = ![x, y, z] ∘ σ := by
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp only [Function.comp_apply, σ, Equiv.symm_apply_apply]
    fin_cases j <;> simp [π, x, y, z, Equiv.swap_apply_def]
  have hz : z + 2 ≤ k := by
    by_contra! h
    have hx' : x = 4 * k + 1 := by omega
    have hy' : y = k - 1 := by omega
    have hz' : z = k - 1 := by omega
    exact hne σ (by rw [ha, hx', hy', hz'])
  have hdonor : k + 1 ≤ x := by omega
  let b : Fin 3 → ℕ := ![x - (k + 1), y, z + k] ∘ σ
  have hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k a := by
    rw [ha]
    exact comp_perm_mem_pebblingMoves σ 0 2 (by decide) (by simpa using hdonor)
      (by funext z; fin_cases z <;> simp [pebblingStep])
  intro hPa
  apply (isP_iff _ _).1 hPa b hb
  by_cases hy : y ≤ k
  · change IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k)
      (![x - (k + 1), y, z + k] ∘ σ)
    rw [Nat.add_comm z k]
    exact pebbling_completeThree_isP_smallMiddle k 1 (x - (k + 1)) y z hk
      (by omega) hzy hy (by omega) σ
  · exact pebbling_completeThree_isP_highMiddle k 1 (x - (k + 1)) y (z + k) hk
      (by omega) (by omega) (by omega) σ

-- Recover the predecessor's counts in the coordinates of an arbitrary labelling.
private theorem predecessor_counts {k : ℕ} {a b : Fin 3 → ℕ} {i j : Fin 3}
    (σ : Equiv.Perm (Fin 3)) (hij : i ≠ j) (hi : k + 1 ≤ a (σ.symm i))
    (h : pebblingStep k a (σ.symm i) (σ.symm j) = b) (v : Fin 3) :
    a (σ.symm v) = if v = j then b (σ.symm v) - k
      else if v = i then b (σ.symm v) + (k + 1) else b (σ.symm v) := by
  have hv := congrFun h (σ.symm v)
  rw [pebblingStep_apply] at hv
  simp only [σ.symm.injective.eq_iff] at hv
  by_cases hj : v = j
  · subst v
    simp only [ite_true] at hv ⊢
    omega
  by_cases hvi : v = i
  · subst v
    simp only [hij, ite_false, ite_true] at hv ⊢
    omega
  simp only [hj, hvi, ite_false] at hv ⊢
  exact hv

-- At total 6k-1 the two winning criteria leave just the exceptional P-shape.
private theorem shape_of_isP_total_sixKSubOne (k : ℕ) (hk : 0 < k) (b : Fin 3 → ℕ)
    (hb : ∑ v, b v = 6 * k - 1) (hp : IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) b) :
    ∃ σ : Equiv.Perm (Fin 3), b = ![4 * k + 1, k - 1, k - 1] ∘ σ := by
  by_cases hbig : ∃ v, 4 * k + 1 ≤ b v
  · by_contra! hn
    exact pebbling_completeThree_isN_of_ge_fourKAddOne k hk b hb hbig hn hp
  · exact False.elim (pebbling_completeThree_isN_of_le_fourK k hk b hb
      (fun v => by
        by_contra! hv
        exact hbig ⟨v, by omega⟩) hp)

-- A winning position at total 6k must be a predecessor of that exceptional position.
private theorem shape_of_isN_total_sixK (k : ℕ) (hk : 0 < k) (a : Fin 3 → ℕ)
    (ha : ∑ v, a v = 6 * k) (hn : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a) :
    ∃ σ : Equiv.Perm (Fin 3), a = ![3 * k + 1, 2 * k, k - 1] ∘ σ := by
  classical
  let G := pebblingGame (⊤ : SimpleGraph (Fin 3)) k
  obtain ⟨b, hb⟩ := not_forall.mp (fun h => hn ((isP_iff G a).2 h))
  have hlegal : b ∈ G.moves a := by
    by_contra h
    exact hb (fun hb' => (h hb').elim)
  have hp : IsP G b := by
    by_contra h
    exact hb (fun _ => h)
  obtain ⟨i, j, hne, hi, hstep⟩ := (mem_pebblingMoves _ _ _ _).mp hlegal
  have ht := sum_pebblingStep_add_one k a hne.ne hi
  rw [hstep, ha] at ht
  obtain ⟨σ, rfl⟩ := shape_of_isP_total_sixKSubOne k hk b (by omega) hp
  obtain ⟨i, rfl⟩ := σ.symm.surjective i
  obtain ⟨j, rfl⟩ := σ.symm.surjective j
  have hij := σ.symm.injective.ne_iff.mp hne.ne
  have hrecv : k ≤ ![4 * k + 1, k - 1, k - 1] j := by
    have h := congrFun hstep (σ.symm j)
    simp [pebblingStep_apply] at h
    omega
  have hj : j = 0 := by fin_cases j <;> simp at hrecv ⊢ <;> omega
  subst j
  have counts := predecessor_counts σ hij hi hstep
  fin_cases i <;> simp at hij
  · exact ⟨σ, by
      funext v
      obtain ⟨v, rfl⟩ := σ.symm.surjective v
      have h := counts v
      fin_cases v <;> simp at h ⊢ <;> omega⟩
  · exact ⟨σ.trans (Equiv.swap 1 2), by
      funext v
      obtain ⟨v, rfl⟩ := σ.symm.surjective v
      have h := counts v
      fin_cases v <;> simp [Equiv.swap_apply_def] at h ⊢ <;> omega⟩

-- There are four legal inverse moves from (3k+1, 2k, k-1). Each predecessor also
-- has a move to a different shape at 6k, and hence cannot itself be a P-position.
private theorem isN_total_sixKAddOne (k : ℕ) (hk : 0 < k) (a : Fin 3 → ℕ)
    (ha : ∑ v, a v = 6 * k + 1) : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a := by
  intro hp
  have hp' := (isP_iff _ _).mp hp
  have donor : ∃ i, k + 1 ≤ a i := by
    by_contra! h
    have h₀ := h (0 : Fin 3)
    have h₁ := h (1 : Fin 3)
    have h₂ := h (2 : Fin 3)
    rw [Fin.sum_univ_three] at ha
    omega
  obtain ⟨i, hi⟩ := donor
  have chooseReceiver : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
  obtain ⟨j, hne⟩ := chooseReceiver i
  let b := pebblingStep k a i j
  have hb : b ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k a :=
    (mem_pebblingMoves _ _ _ _).mpr ⟨i, j, hne, hi, rfl⟩
  have hsum : ∑ v, b v = 6 * k := by
    have h := sum_pebblingStep_add_one k a hne hi
    change (∑ v, b v) + 1 = _ at h
    omega
  obtain ⟨σ, hshape⟩ := shape_of_isN_total_sixK k hk b hsum (hp' b hb)
  obtain ⟨i, rfl⟩ := σ.symm.surjective i
  obtain ⟨j, rfl⟩ := σ.symm.surjective j
  have hij := σ.symm.injective.ne_iff.mp hne
  have hstep : pebblingStep k a (σ.symm i) (σ.symm j) = ![3 * k + 1, 2 * k, k - 1] ∘ σ :=
    hshape
  have hrecv : k ≤ ![3 * k + 1, 2 * k, k - 1] j := by
    have h := congrFun hstep (σ.symm j)
    simp [pebblingStep_apply] at h
    omega
  have h0 := predecessor_counts σ hij hi hstep 0
  have h1 := predecessor_counts σ hij hi hstep 1
  have h2 := predecessor_counts σ hij hi hstep 2
  clear hstep hi hb hshape hsum b hne
  -- The exceptional N-shape contains a pile of size k-1. A legal move leaving
  -- all three piles at least k therefore refutes hp.
  have finish (s t : Fin 3) (hst : s ≠ t) (hs : k + 1 ≤ a (σ.symm s))
      (hmin : ∀ v, k ≤ pebblingStep k a (σ.symm s) (σ.symm t) (σ.symm v)) : False := by
    let c := pebblingStep k a (σ.symm s) (σ.symm t)
    have hst' := σ.symm.injective.ne hst
    have hc : c ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) k a :=
      (mem_pebblingMoves _ _ _ _).mpr ⟨_, _, hst', hs, rfl⟩
    have ht := sum_pebblingStep_add_one k a hst' hs
    change (∑ v, c v) + 1 = _ at ht
    obtain ⟨τ, hτ⟩ := shape_of_isN_total_sixK k hk c (by omega) (hp' c hc)
    obtain ⟨v, hv⟩ := σ.symm.surjective (τ.symm 2)
    have hv' := hmin v
    change k ≤ c (σ.symm v) at hv'
    rw [hv, hτ] at hv'
    simp at hv'
    omega
  fin_cases i <;> fin_cases j <;> simp at hij hrecv h0 h1 h2 <;> try omega
  · -- (4k+2, k, k-1) goes to (3k+1, k, 2k-1).
    apply finish 0 2 (by decide) (by omega)
    intro v
    fin_cases v <;> simp [pebblingStep_apply, σ.symm.injective.eq_iff, h0, h1, h2] <;> omega
  · -- (2k+1, 3k+1, k-1) goes to (k, 3k+1, 2k-1).
    apply finish 0 2 (by decide) (by omega)
    intro v
    fin_cases v <;> simp [pebblingStep_apply, σ.symm.injective.eq_iff, h0, h1, h2] <;> omega
  · -- (2k+1, 2k, 2k) goes to (k, 3k, 2k).
    apply finish 0 1 (by decide) (by omega)
    intro v
    fin_cases v <;> simp [pebblingStep_apply, σ.symm.injective.eq_iff, h0, h1, h2] <;> omega
  · -- (3k+1, k, 2k) goes to (2k, k, 3k).
    apply finish 0 2 (by decide) (by omega)
    intro v
    fin_cases v <;> simp [pebblingStep_apply, σ.symm.injective.eq_iff, h0, h1, h2] <;> omega

private theorem exists_isP_of_le_sixK (k : ℕ) (hk : 0 < k) (m : ℕ) (hm : m ≤ 6 * k) :
    ∃ a : Fin 3 → ℕ, (∑ v, a v) = m ∧ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) k) a := by
  by_cases hEven : m % 2 = 0
  · let t := m / 2
    have hmt : m = 2 * t := by dsimp [t]; omega
    let a : Fin 3 → ℕ := ![t, t, 0]
    have hsum : ∑ v, a v = m := by simp [Fin.sum_univ_three, a]; omega
    have hcap : ∀ v, a v ≤ t := by intro v; fin_cases v <;> simp [a]
    refine ⟨a, hsum, ?_⟩
    by_cases ht : t ≤ k
    · exact pebblingGame_isP_of_forall_le _ _ _ fun v => (hcap v).trans ht
    · exact pebbling_completeThree_isP_of_le k (3 * k - t) hk (by omega) a (by omega)
        fun v => (hcap v).trans (by omega)
  · by_cases hsmall : m ≤ 3 * k
    · -- Distribute at most k pebbles to each of the three piles.
      let a : Fin 3 → ℕ := ![min m k, min (m - k) k, m - 2 * k]
      refine ⟨a, ?_, pebblingGame_isP_of_forall_le _ _ _ ?_⟩
      · simp [Fin.sum_univ_three, a]
        omega
      · intro v
        fin_cases v
        · exact min_le_right _ _
        · exact min_le_right _ _
        · change m - 2 * k ≤ k
          omega
    · -- Write the odd total as 2k+3+2(u+v), with both receivers below k.
      let t := (m - (2 * k + 3)) / 2
      have ht : m = 2 * k + 3 + 2 * t := by dsimp [t]; omega
      let u := min t (k - 1)
      let v := t - u
      have hu : u < k := by dsimp [u]; omega
      have hv : v < k := by dsimp [v, u]; omega
      let a : Fin 3 → ℕ := ![2 * k + 3 + t, u, v]
      have hsum : ∑ i, a i = m := by simp [a, Fin.sum_univ_three, v]; omega
      refine ⟨a, hsum, pebbling_completeThree_isP_of_large_source k hk 0 a ?_ ?_⟩
      · intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact hu
        · exact hv
      · simp only [hsum]
        change m + (2 * k + 3) = 2 * (2 * k + 3 + t)
        omega

/-- **All-N threshold of $(k+1:k)$-pebbling on $K_3$.** For every positive integer $k$, the least
number $m$ such that every $(k+1:k)$-pebbling game on the complete graph $K_3$ with $m$ pebbles in
total is an N-game, written $m^{(k+1:k)}(K_3)$, exists and equals $6k + 1$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 2. -/
public theorem isLeast_pebblingAllNTotals_completeThree (k : ℕ) (hk : 0 < k) :
    IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 3)) k) (6 * k + 1) := by
  constructor
  · intro a ha
    exact isN_total_sixKAddOne k hk a ha
  · intro m hm
    by_contra! h
    obtain ⟨a, hsum, hp⟩ := exists_isP_of_le_sixK k hk m (by omega)
    exact hm a hsum hp

end MetaMathlibExt
