/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CubicalRandomWalk.FaceKernel
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Unfolding the random walk on a cubical complex

The unfolded walk is the walk on `ℝⁿ` whose moves add a uniform displacement to a uniformly chosen
coordinate. For displacements uniform on `(-h, h)` with `0 < h < 1` and a starting point with no
integer coordinate, `lintegral_walkState` expresses the expectation of a measurable function, with
values in `[0, ∞]`, of the state of the random walk on a cubical complex as an expectation over the
unfolded walk: that of the iterated average over the cubes incident to the faces that correspond to
the integer levels it crosses, evaluated at its folded position.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WantedExt.Biology.CubicalRandomWalkWanted

variable {n : ℕ} {X : Type*} [MetricSpace X] {C : CubicalComplex n X}

/-- Folding measures the distance to a nearest even integer. -/
private theorem foldCoordinate_eq_abs {x : ℝ} {m : ℤ} (h : |x - 2 * m| ≤ 1) :
    foldCoordinate x = |x - 2 * m| := by
  have h1 := Int.floor_le (x / 2)
  have h2 := Int.lt_floor_add_one (x / 2)
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have h5 : ⌊x / 2⌋ < m + 1 := by exact_mod_cast (show (⌊x / 2⌋ : ℝ) < m + 1 by linarith)
  have h6 : m - 2 < ⌊x / 2⌋ := by exact_mod_cast (show (m : ℝ) - 2 < ⌊x / 2⌋ by linarith)
  have h7 : ⌊x / 2⌋ = m ∨ ⌊x / 2⌋ = m - 1 := by omega
  unfold foldCoordinate
  rcases h7 with h7 | h7 <;> rw [h7] at h1 h2 ⊢ <;> push_cast at h1 h2 ⊢
  · rw [ite_eq_left (by linarith), abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos (by linarith)]
    split_ifs <;> linarith

private theorem foldCoordinate_eq_abs_round (x : ℝ) :
    foldCoordinate x = |x - 2 * round (x / 2)| := by
  apply foldCoordinate_eq_abs
  have := abs_sub_round (x / 2)
  rw [show x - 2 * (round (x / 2) : ℝ) = 2 * (x / 2 - round (x / 2)) by ring, abs_mul, abs_two]
  linarith

/-- The folded value of a real number lies in the unit interval. -/
theorem foldCoordinate_mem_Icc (x : ℝ) : foldCoordinate x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [foldCoordinate_eq_abs_round]
  refine ⟨abs_nonneg _, ?_⟩
  have := abs_sub_round (x / 2)
  rw [show x - 2 * (round (x / 2) : ℝ) = 2 * (x / 2 - round (x / 2)) by ring, abs_mul, abs_two]
  linarith

private theorem foldCoordinate_eq_norm (x : ℝ) : foldCoordinate x = ‖(x : AddCircle (2 : ℝ))‖ := by
  rw [foldCoordinate_eq_abs_round, AddCircle.norm_eq]
  congr 2
  rw [show (2 : ℝ)⁻¹ * x = x / 2 by ring]
  ring

private theorem continuous_foldCoordinate : Continuous foldCoordinate := by
  have : foldCoordinate = fun x : ℝ => ‖(x : AddCircle (2 : ℝ))‖ :=
    funext foldCoordinate_eq_norm
  rw [this]
  exact continuous_norm.comp (AddCircle.continuous_mk' 2)

/-- If `j ≤ x ≤ j + 1` for an integer `j`, the folded value of `x` is `x - j` if `j` is even and
`j + 1 - x` if `j` is odd. -/
theorem foldCoordinate_of_mem {x : ℝ} {j : ℤ} (h0 : j ≤ x) (h1 : x ≤ j + 1) :
    foldCoordinate x = if Even j then x - j else j + 1 - x := by
  split_ifs with hj
  · obtain ⟨m, rfl⟩ := hj
    push_cast at h0 h1 ⊢
    rw [foldCoordinate_eq_abs (m := m), abs_of_nonneg] <;> try rw [abs_le]
    · ring
    · linarith
    · constructor <;> linarith
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 hj
    push_cast at h0 h1 ⊢
    rw [foldCoordinate_eq_abs (m := m + 1), abs_of_nonpos] <;> try rw [abs_le]
    · push_cast; ring
    · push_cast; linarith
    · push_cast; constructor <;> linarith

/-- One move of a folded coordinate by less than one between two values that are not integers: with
the sign of the folding map at `x`, the folded value moves by the displacement and is reflected once
when the unfolded value crosses an integer, at the end `1` exactly when that integer is odd. -/
private theorem fold_add {x δ : ℝ} (hx : ∀ z : ℤ, x ≠ z) (hδ : |δ| < 1) (hx' : ∀ z : ℤ, x + δ ≠ z) :
    let ε : ℝ := if Even ⌊x⌋ then 1 else -1
    let z := foldCoordinate x + ε * δ
    foldCoordinate (x + δ) = reflectOnce z ∧
      (⌊x + δ⌋ ≠ ⌊x⌋ ↔ z < 0 ∨ 1 < z) ∧
      (⌊x + δ⌋ ≠ ⌊x⌋ → (Odd (max ⌊x⌋ ⌊x + δ⌋) ↔ 1 < z)) := by
  intro ε z
  obtain ⟨hδ0, hδ1⟩ := abs_lt.1 hδ
  have h0 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hx _))
  have h1 := Int.lt_floor_add_one x
  have h0' : (⌊x + δ⌋ : ℝ) < x + δ := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hx' _))
  have h1' := Int.lt_floor_add_one (x + δ)
  have e1 := foldCoordinate_of_mem h0.le h1.le
  have e2 := foldCoordinate_of_mem h0'.le h1'.le
  have hz : z = foldCoordinate x + ε * δ := rfl
  have hε : ε = if Even ⌊x⌋ then 1 else -1 := rfl
  clear_value z ε
  have h5 : ⌊x + δ⌋ < ⌊x⌋ + 2 := by
    exact_mod_cast (show (⌊x + δ⌋ : ℝ) < ⌊x⌋ + 2 by linarith)
  have h6 : ⌊x⌋ - 2 < ⌊x + δ⌋ := by
    exact_mod_cast (show (⌊x⌋ : ℝ) - 2 < ⌊x + δ⌋ by linarith)
  have h7 : ⌊x + δ⌋ = ⌊x⌋ ∨ ⌊x + δ⌋ = ⌊x⌋ + 1 ∨ ⌊x + δ⌋ = ⌊x⌋ - 1 := by omega
  generalize ⌊x⌋ = j at *
  generalize ⌊x + δ⌋ = j' at *
  rw [e2]
  unfold reflectOnce
  by_cases hj : Even j
  · rw [ite_eq_left hj] at e1 hε
    rw [e1, hε] at hz
    rcases h7 with rfl | rfl | rfl
    · rw [ite_eq_left hj, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      refine ⟨by linarith, ⟨fun h => absurd rfl h, ?_⟩, fun h => absurd rfl h⟩
      rintro (h | h) <;> linarith
    · push_cast at h0' h1' e2 ⊢
      have hodd : Odd (j + 1) := hj.add_one
      rw [ite_eq_right (Int.not_even_iff_odd.2 hodd), ite_eq_right (by linarith),
        ite_eq_left (by linarith), max_eq_right (by omega)]
      refine ⟨by linarith, ⟨fun _ => Or.inr (by linarith), fun _ => by omega⟩, fun _ => ?_⟩
      exact ⟨fun _ => by linarith, fun _ => hodd⟩
    · push_cast at h0' h1' e2 ⊢
      have hodd : Odd (j - 1) := hj.sub_odd odd_one
      rw [ite_eq_right (Int.not_even_iff_odd.2 hodd), ite_eq_left (by linarith),
        max_eq_left (by omega)]
      refine ⟨by linarith, ⟨fun _ => Or.inl (by linarith), fun _ => by omega⟩, fun _ => ?_⟩
      exact ⟨fun h => absurd hj (Int.not_even_iff_odd.2 h), fun h => by linarith⟩
  · rw [ite_eq_right hj] at e1 hε
    rw [e1, hε] at hz
    have hj' := Int.not_even_iff_odd.1 hj
    rcases h7 with rfl | rfl | rfl
    · rw [ite_eq_right hj, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      refine ⟨by linarith, ⟨fun h => absurd rfl h, ?_⟩, fun h => absurd rfl h⟩
      rintro (h | h) <;> linarith
    · push_cast at h0' h1' e2 ⊢
      have heven : Even (j + 1) := hj'.add_one
      rw [ite_eq_left heven, ite_eq_left (by linarith), max_eq_right (by omega)]
      refine ⟨by linarith, ⟨fun _ => Or.inl (by linarith), fun _ => by omega⟩, fun _ => ?_⟩
      exact ⟨fun h => absurd heven (Int.not_even_iff_odd.2 h), fun h => by linarith⟩
    · push_cast at h0' h1' e2 ⊢
      have heven : Even (j - 1) := hj'.sub_odd odd_one
      rw [ite_eq_left heven, ite_eq_right (by linarith), ite_eq_left (by linarith),
        max_eq_left (by omega)]
      refine ⟨by linarith, ⟨fun _ => Or.inr (by linarith), fun _ => by omega⟩, fun _ => ?_⟩
      exact ⟨fun _ => by linarith, fun _ => hj'⟩

/-- The point of the unit cube obtained from a point of `ℝⁿ` by folding every coordinate. -/
noncomputable def foldPoint (x : Fin n → ℝ) : Cube n :=
  ⟨WithLp.toLp 2 fun k => foldCoordinate (x k), fun k => foldCoordinate_mem_Icc (x k)⟩

/-- The folding map from `ℝⁿ` to the unit cube is continuous. -/
theorem continuous_foldPoint : Continuous (foldPoint : (Fin n → ℝ) → Cube n) := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => continuous_foldCoordinate.comp (continuous_apply k))

/-- The point `x` moved by `a.2` in the coordinate `a.1`. -/
noncomputable def movePoint (x : Fin n → ℝ) (a : Fin n × ℝ) : Fin n → ℝ :=
  Function.update x a.1 (x a.1 + a.2)

/-- The side of the cube that a move `a` of the unfolded walk from `x` crosses. It is `none` if the
coordinate `a.1` has the same floor before and after the move. Otherwise it is the side of that
coordinate onto which the larger of the two floors folds: the end `1` if that integer is odd and the
end `0` if it is even. For a displacement of absolute value less than one between two values that
are not integers, this integer is the only one between them. -/
noncomputable def crossedSide (x : Fin n → ℝ) (a : Fin n × ℝ) : Option (Fin n × Bool) :=
  if ⌊x a.1 + a.2⌋ = ⌊x a.1⌋ then none
  else some (a.1, decide (Odd (max ⌊x a.1⌋ ⌊x a.1 + a.2⌋)))

/-- The position after `M` moves `a` of the unfolded walk that starts at `x`. -/
noncomputable def unfoldedPosition : (M : ℕ) → (Fin n → ℝ) → (Fin M → Fin n × ℝ) → Fin n → ℝ
  | 0, x, _ => x
  | M + 1, x, a => unfoldedPosition M (movePoint x (a 0)) (Fin.tail a)

/-- The sides that the `M` moves `a` of the unfolded walk from `x` cross, in order, as given by
`crossedSide`; a move that crosses none adds no entry. -/
noncomputable def unfoldedCrossings :
    (M : ℕ) → (Fin n → ℝ) → (Fin M → Fin n × ℝ) → List (Fin n × Bool)
  | 0, _, _ => []
  | M + 1, x, a =>
    (crossedSide x (a 0)).toList ++ unfoldedCrossings M (movePoint x (a 0)) (Fin.tail a)

/-- The state of the walk on the complex after the `M` moves `a` from the state `y`. -/
noncomputable def walkState (A : FaceAtlas C) :
    (M : ℕ) → WalkState C → (Fin M → Fin n × ℝ × ℝ) → WalkState C
  | 0, y, _ => y
  | M + 1, y, a => walkState A M (walkStep C A y (a 0)) (Fin.tail a)

/-- The state that `runWalk` reaches after `M` moves is the state `walkState` of the walk run on the
vector of the first `M` moves. -/
theorem runWalk_eq_walkState (A : FaceAtlas C) (y : WalkState C) (input : ℕ → Fin n × ℝ × ℝ)
    (M : ℕ) : runWalk C A y input M = walkState A M y fun j => input j := by
  have shift : ∀ (M : ℕ) (y : WalkState C) (input : ℕ → Fin n × ℝ × ℝ),
      runWalk C A y input (M + 1) =
        runWalk C A (walkStep C A y (input 0)) (fun j => input (j + 1)) M := by
    intro M
    induction M with
    | zero => intro y input; rfl
    | succ M ih => intro y input; rw [runWalk, ih]; rfl
  induction M generalizing y input with
  | zero => rfl
  | succ M ih => rw [shift, ih]; rfl

/-- The law of one move of the walk on the complex with displacement uniform on `(-h, h)`: the
coordinate is uniform on `Fin n`, the face-choice number is uniform on `[0, 1)`, and the three are
independent. It is the zero measure if `n = 0` or `h ≤ 0`. -/
noncomputable def inputLaw (n : ℕ) (h : ℝ) : Measure (Fin n × ℝ × ℝ) :=
  (uniformOn (Set.univ : Set (Fin n))).prod
    ((cond volume (Set.Ioo (-h) h)).prod (cond volume (Set.Ico (0 : ℝ) 1)))

/-- The law of the coordinate and the displacement of one move: a coordinate uniform on `Fin n` and
an independent displacement uniform on `(-h, h)`. It is the zero measure if `n = 0` or `h ≤ 0`. -/
noncomputable def stepLaw (n : ℕ) (h : ℝ) : Measure (Fin n × ℝ) :=
  (uniformOn (Set.univ : Set (Fin n))).prod (cond volume (Set.Ioo (-h) h))

/-- The index of the cube chosen by the face-choice number `ξ` among `d` cubes. -/
private noncomputable def choiceIndex {d : ℕ} (hd : 0 < d) (ξ : ℝ) : Fin d :=
  ⟨Nat.floor (ξ * d) % d, Nat.mod_lt _ hd⟩

private theorem measurable_choiceIndex {d : ℕ} (hd : 0 < d) : Measurable (choiceIndex hd) := by
  have h1 : Measurable fun ξ : ℝ => Nat.floor (ξ * d) :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact (measurable_from_nat (f := fun m : ℕ => (⟨m % d, Nat.mod_lt _ hd⟩ : Fin d))).comp h1

/-- A uniform face-choice number selects each of the `d` cubes with probability `1 / d`. -/
private theorem lintegral_choiceIndex {d : ℕ} (hd : 0 < d) (H : Fin d → ℝ≥0∞) :
    ∫⁻ ξ, H (choiceIndex hd ξ) ∂(cond volume (Set.Ico (0 : ℝ) 1)) =
      (d : ℝ≥0∞)⁻¹ * ∑ j, H j := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpre : ∀ j : Fin d, Set.Ico (0 : ℝ) 1 ∩ choiceIndex hd ⁻¹' {j} =
      Set.Ico ((j : ℝ) / d) (((j : ℝ) + 1) / d) := by
    intro j
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      have h3 : Nat.floor (ξ * d) < d := by
        rw [Nat.floor_lt (by positivity)]; nlinarith
      have h4 : Nat.floor (ξ * d) = j := by
        rw [← congrArg Fin.val h2]; exact (Nat.mod_eq_of_lt h3).symm
      have h5 := (Nat.floor_eq_iff (by positivity)).1 h4
      rw [div_le_iff₀ hd', lt_div_iff₀ hd']
      exact h5
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hd'] at h1
      rw [lt_div_iff₀ hd'] at h2
      have h0 : 0 ≤ ξ := by
        by_contra hneg
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        nlinarith
      have hj : (j : ℝ) + 1 ≤ d := by exact_mod_cast j.2
      have h4 : Nat.floor (ξ * d) = j := (Nat.floor_eq_iff (by positivity)).2 ⟨h1, h2⟩
      refine ⟨⟨h0, by nlinarith⟩, Fin.ext ?_⟩
      change Nat.floor (ξ * d) % d = j
      rw [h4, Nat.mod_eq_of_lt j.2]
  have hvol : volume (Set.Ico (0 : ℝ) 1) = 1 := by simp
  rw [← lintegral_map (f := H) (measurable_of_finite _) (measurable_choiceIndex hd),
    lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply (measurable_choiceIndex hd) (measurableSet_singleton j),
    cond_apply measurableSet_Ico, hpre, hvol, inv_one, one_mul, Real.volume_Ico, mul_comm]
  congr 1
  rw [show ((j : ℝ) + 1) / d - j / d = (d : ℝ)⁻¹ by field_simp; ring, ENNReal.ofReal_inv_of_pos hd',
    ENNReal.ofReal_natCast]

/-- The point of the cube after a move of `δ` in the coordinate `k`, reflected once and kept in
the cube. -/
private noncomputable def moveCube (u : Cube n) (k : Fin n) (δ : ℝ) : Cube n :=
  ⟨WithLp.toLp 2 (Function.update (fun i => u.1 i) k (max 0 (min (reflectOnce (u.1 k + δ)) 1))),
    fun i => by
      by_cases h : i = k
      · subst h; simp
      · simpa [h] using u.2 i⟩

/-- The state of the walk with cell `c` and coordinates `u`. -/
def stateOf (c : C.Cell n) (u : Cube n) : WalkState C := (c, u)

/-- The state after crossing the side `s` of the cell `c` with the face-choice number `ξ`. -/
private noncomputable def crossTo (A : FaceAtlas C) (c : C.Cell n) (s : Fin n × Bool) (ξ : ℝ)
    (v : Cube n) : WalkState C :=
  stateOf (A.neighbor (A.face c s) (choiceIndex (A.degree_pos _) ξ))
    ((A.identify c s (choiceIndex (A.degree_pos _) ξ)).symm v)

private theorem walkStep_eq (A : FaceAtlas C) (c : C.Cell n) (u : Cube n) (k : Fin n) (δ ξ : ℝ) :
    walkStep C A (stateOf c u) (k, δ, ξ) =
      if reflectOnce (u.1 k + δ) ∈ Set.Icc (0 : ℝ) 1 then
        if u.1 k + δ < 0 ∨ 1 < u.1 k + δ then
          crossTo A c (k, decide (1 < u.1 k + δ)) ξ (moveCube u k δ)
        else stateOf c (moveCube u k δ)
      else stateOf c u := by
  have hiff : (∀ i, (WithLp.toLp 2 (Function.update (fun i => u.1 i) k
      (reflectOnce (u.1 k + δ))) : EuclideanSpace ℝ (Fin n)) i ∈ Set.Icc (0 : ℝ) 1) ↔
      reflectOnce (u.1 k + δ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · intro h; simpa using h k
    · intro h i
      by_cases hi : i = k
      · subst hi; simpa using h
      · simpa [hi] using u.2 i
  by_cases h : reflectOnce (u.1 k + δ) ∈ Set.Icc (0 : ℝ) 1
  · have hv : (⟨WithLp.toLp 2 (Function.update (fun i => u.1 i) k (reflectOnce (u.1 k + δ))),
        hiff.2 h⟩ : Cube n) = moveCube u k δ := by
      unfold moveCube
      congr 3
      rw [min_eq_left h.2, max_eq_right h.1]
    rw [ite_eq_left h, ← hv]
    unfold walkStep
    exact dite_eq_left (hiff.2 h)
  · rw [ite_eq_right h]
    unfold walkStep
    exact dite_eq_right fun h' => h (hiff.1 h')

private theorem measurable_reflectOnce : Measurable reflectOnce := by
  unfold reflectOnce
  exact Measurable.ite measurableSet_Iio measurable_neg
    (Measurable.ite measurableSet_Ioi (measurable_const.sub measurable_id) measurable_id)

/-- A function `g` on `α × (Fin n × β)` is measurable if, for every index `k`, the function
`(x, y) ↦ g (x, (k, y))` is measurable. -/
theorem measurable_of_fin_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : α × (Fin n × β) → γ}
    (h : ∀ k, Measurable fun q : α × β => g (q.1, (k, q.2))) : Measurable g := by
  have h1 : Measurable fun r : Fin n × (α × β) => g (r.2.1, (r.1, r.2.2)) :=
    measurable_from_prod_countable_right h
  exact h1.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private theorem measurable_moveCube (k : Fin n) :
    Measurable fun p : Cube n × ℝ => moveCube p.1 k p.2 := by
  have hcoord : ∀ i, Measurable fun p : Cube n × ℝ => p.1.1 i := fun i => by fun_prop
  refine Measurable.subtype_mk ?_
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  by_cases h : i = k
  · subst h
    simp only [Function.update_self]
    exact measurable_const.max
      ((measurable_reflectOnce.comp ((hcoord i).add measurable_snd)).min measurable_const)
  · simpa only [Function.update_of_ne h] using hcoord i

private lemma measurable_comp_crossTo {β : Type*} [MeasurableSpace β] (A : FaceAtlas C)
    (Θ : C.Cell n → Cube n × β → ℝ≥0∞) (hΘ : ∀ c, Measurable (Θ c)) (c : C.Cell n)
    (s : Fin n × Bool) :
    Measurable fun p : ℝ × (Cube n × β) => Θ (crossTo A c s p.1 p.2.1).1
      ((crossTo A c s p.1 p.2.1).2, p.2.2) := by
  have h1 : Measurable fun q : Fin (A.degree (A.face c s)) × (Cube n × β) =>
      Θ (A.neighbor (A.face c s) q.1) ((A.identify c s q.1).symm q.2.1, q.2.2) := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact (hΘ (A.neighbor (A.face c s) j)).comp
      (((A.identify c s j).symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  exact h1.comp (((measurable_choiceIndex (A.degree_pos _)).comp measurable_fst).prodMk
    measurable_snd)

private theorem measurable_comp_walkStep {β : Type*} [MeasurableSpace β] (A : FaceAtlas C)
    (Θ : C.Cell n → Cube n × β → ℝ≥0∞) (hΘ : ∀ c, Measurable (Θ c)) (c : C.Cell n) :
    Measurable fun p : (Cube n × β) × (Fin n × ℝ × ℝ) =>
      Θ (walkStep C A (stateOf c p.1.1) p.2).1 ((walkStep C A (stateOf c p.1.1) p.2).2, p.1.2) := by
  refine measurable_of_fin_fst fun k => ?_
  have hz : Measurable fun q : (Cube n × β) × (ℝ × ℝ) => q.1.1.1 k + q.2.1 := by fun_prop
  have hv : Measurable fun q : (Cube n × β) × (ℝ × ℝ) => (moveCube q.1.1 k q.2.1, q.1.2) :=
    ((measurable_moveCube k).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_fst)
  have hξ : Measurable fun q : (Cube n × β) × (ℝ × ℝ) => q.2.2 :=
    measurable_snd.comp measurable_snd
  have hrw : (fun q : (Cube n × β) × (ℝ × ℝ) =>
      Θ (walkStep C A (stateOf c q.1.1) (k, q.2)).1
        ((walkStep C A (stateOf c q.1.1) (k, q.2)).2, q.1.2)) = fun q =>
      if reflectOnce (q.1.1.1 k + q.2.1) ∈ Set.Icc (0 : ℝ) 1 then
        if q.1.1.1 k + q.2.1 < 0 ∨ 1 < q.1.1.1 k + q.2.1 then
          if 1 < q.1.1.1 k + q.2.1 then
            Θ (crossTo A c (k, true) q.2.2 (moveCube q.1.1 k q.2.1)).1
              ((crossTo A c (k, true) q.2.2 (moveCube q.1.1 k q.2.1)).2, q.1.2)
          else Θ (crossTo A c (k, false) q.2.2 (moveCube q.1.1 k q.2.1)).1
              ((crossTo A c (k, false) q.2.2 (moveCube q.1.1 k q.2.1)).2, q.1.2)
        else Θ c (moveCube q.1.1 k q.2.1, q.1.2)
      else Θ c (q.1.1, q.1.2) := by
    funext ⟨⟨u, b⟩, δ, ξ⟩
    simp only
    rw [walkStep_eq]
    by_cases h1 : reflectOnce (u.1 k + δ) ∈ Set.Icc (0 : ℝ) 1
    · by_cases h2 : u.1 k + δ < 0 ∨ 1 < u.1 k + δ
      · by_cases h3 : 1 < u.1 k + δ
        · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, decide_eq_true h3]
        · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, decide_eq_false h3]
      · simp only [ite_eq_left h1, ite_eq_right h2]; rfl
    · simp only [ite_eq_right h1]; rfl
  rw [hrw]
  refine Measurable.ite ((measurable_reflectOnce.comp hz) measurableSet_Icc)
    (Measurable.ite ((measurableSet_lt hz measurable_const).union
      (measurableSet_lt measurable_const hz)) (Measurable.ite (measurableSet_lt measurable_const hz)
        ((measurable_comp_crossTo A Θ hΘ c (k, true)).comp (hξ.prodMk hv))
        ((measurable_comp_crossTo A Θ hΘ c (k, false)).comp (hξ.prodMk hv))) ((hΘ c).comp hv))
    ((hΘ c).comp measurable_fst)

private theorem measurable_comp_walkState_prod (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞)
    (hf : ∀ c, Measurable (f c)) (M : ℕ) (c : C.Cell n) :
    Measurable fun p : Cube n × (Fin M → Fin n × ℝ × ℝ) =>
      f (walkState A M (stateOf c p.1) p.2).1 (walkState A M (stateOf c p.1) p.2).2 := by
  induction M generalizing c with
  | zero => exact (hf c).comp measurable_fst
  | succ M ih =>
    have h1 := measurable_comp_walkStep A (β := Fin M → Fin n × ℝ × ℝ)
      (fun c' q => f (walkState A M (stateOf c' q.1) q.2).1 (walkState A M (stateOf c' q.1) q.2).2)
      ih c
    refine h1.comp (g := fun p : (Cube n × (Fin M → Fin n × ℝ × ℝ)) × (Fin n × ℝ × ℝ) => _)
      (f := fun p : Cube n × (Fin (M + 1) → Fin n × ℝ × ℝ) => ((p.1, Fin.tail p.2), p.2 0)) ?_
    refine (measurable_fst.prodMk ?_).prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd

/-- If `f c` is measurable on the unit cube for every top cell `c`, then the value of `f` at the
state of the walk after `M` moves from a fixed state is a measurable function of the vector of
moves. -/
theorem measurable_comp_walkState (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞)
    (hf : ∀ c, Measurable (f c)) (M : ℕ) (y : WalkState C) :
    Measurable fun a => f (walkState A M y a).1 (walkState A M y a).2 :=
  (measurable_comp_walkState_prod A f hf M y.1).comp (measurable_const (a := y.2) |>.prodMk
    measurable_id)

/-- The iterated average along the sides that the `M` moves `a` of the unfolded walk from `x` cross,
as a function of a cell and its frame. The averaged function takes, at a cell `c'` with frame `F'`,
the value of `f c'` at the folded final position of the unfolded walk, carried back by `F'`. -/
noncomputable def unfoldedAverage (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞) (M : ℕ)
    (x : Fin n → ℝ) (a : Fin M → Fin n × ℝ) : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞ :=
  recordOp A (unfoldedCrossings M x a)
    fun c' F' => f c' (F'.symm (foldPoint (unfoldedPosition M x a)))

/-- The average over the cubes incident to the face that one move crosses; it is `g` itself when no
level is crossed. -/
private noncomputable def moveOp (A : FaceAtlas C) (x : Fin n → ℝ) (a : Fin n × ℝ)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞ :=
  recordOp A (crossedSide x a).toList g

private theorem unfoldedAverage_succ (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞) (M : ℕ)
    (x : Fin n → ℝ) (a : Fin (M + 1) → Fin n × ℝ) :
    unfoldedAverage A f (M + 1) x a =
      moveOp A x (a 0) (unfoldedAverage A f M (movePoint x (a 0)) (Fin.tail a)) := by
  unfold unfoldedAverage moveOp
  rw [unfoldedCrossings]
  simp only [recordOp, List.foldr_append]
  rfl

private theorem moveOp_apply (A : FaceAtlas C) (x : Fin n → ℝ) (k : Fin n) (δ : ℝ)
    (g : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    moveOp A x (k, δ) g c F =
      if ⌊x k + δ⌋ = ⌊x k⌋ then g c F
      else if Odd (max ⌊x k⌋ ⌊x k + δ⌋) then crossOp A (k, true) g c F
      else crossOp A (k, false) g c F := by
  unfold moveOp crossedSide
  by_cases h1 : ⌊x k + δ⌋ = ⌊x k⌋
  · simp [h1, recordOp]
  · by_cases h2 : Odd (max ⌊x k⌋ ⌊x k + δ⌋)
    · simp only [ite_eq_right h1, ite_eq_left h2, decide_eq_true h2]; rfl
    · simp only [ite_eq_right h1, ite_eq_right h2, decide_eq_false h2]; rfl

/-- For a fixed coordinate `k`, the point `x` moved by `δ` in the coordinate `k` is a measurable
function of the pair `(x, δ)`. -/
theorem measurable_movePoint (k : Fin n) :
    Measurable fun p : (Fin n → ℝ) × ℝ => movePoint p.1 (k, p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = k
  · subst h
    simp only [movePoint, Function.update_self]
    fun_prop
  · simp only [movePoint, Function.update_of_ne h]
    fun_prop

private lemma measurable_moveOp {β : Type*} [MeasurableSpace β] (A : FaceAtlas C)
    (G : (Fin n → ℝ) × β → C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞)
    (hG : ∀ c F, Measurable fun p => G p c F) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    Measurable fun p : ((Fin n → ℝ) × β) × (Fin n × ℝ) =>
      moveOp A p.1.1 p.2 (G (movePoint p.1.1 p.2, p.1.2)) c F := by
  refine measurable_of_fin_fst fun k => ?_
  simp only [moveOp_apply]
  have hx : Measurable fun q : ((Fin n → ℝ) × β) × ℝ => q.1.1 k := by fun_prop
  have hx' : Measurable fun q : ((Fin n → ℝ) × β) × ℝ => q.1.1 k + q.2 := by fun_prop
  have hp : Measurable fun q : ((Fin n → ℝ) × β) × ℝ => (movePoint q.1.1 (k, q.2), q.1.2) :=
    ((measurable_movePoint k).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hop : ∀ s, Measurable fun q : ((Fin n → ℝ) × β) × ℝ =>
      crossOp A s (G (movePoint q.1.1 (k, q.2), q.1.2)) c F := fun s => by
    unfold crossOp
    exact (Finset.measurable_sum _ fun j _ => (hG _ _).comp hp).const_mul _
  refine Measurable.ite (measurableSet_eq_fun hx'.floor hx.floor) ((hG c F).comp hp)
    (Measurable.ite ?_ (hop _) (hop _))
  exact (hx.floor.max hx'.floor) (MeasurableSet.of_discrete (s := {z : ℤ | Odd z}))

private theorem measurable_unfoldedAverage (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞)
    (hf : ∀ c, Measurable (f c)) (M : ℕ) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    Measurable fun p : (Fin n → ℝ) × (Fin M → Fin n × ℝ) => unfoldedAverage A f M p.1 p.2 c F := by
  induction M generalizing c F with
  | zero =>
    exact ((hf c).comp (F.symm.continuous.comp continuous_foldPoint).measurable).comp measurable_fst
  | succ M ih =>
    simp only [unfoldedAverage_succ]
    have h1 := measurable_moveOp A (β := Fin M → Fin n × ℝ)
      (fun p => unfoldedAverage A f M p.1 p.2) ih c F
    refine h1.comp (g := fun p : ((Fin n → ℝ) × (Fin M → Fin n × ℝ)) × (Fin n × ℝ) => _)
      (f := fun p : (Fin n → ℝ) × (Fin (M + 1) → Fin n × ℝ) => ((p.1, Fin.tail p.2), p.2 0)) ?_
    refine (measurable_fst.prodMk ?_).prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd

/-- If `f c` is measurable on the unit cube for every top cell `c`, then `unfoldedAverage`, for a
fixed starting point, cell and frame, is a measurable function of the vector of moves. -/
theorem measurable_unfoldedAverage_right (A : FaceAtlas C) (f : C.Cell n → Cube n → ℝ≥0∞)
    (hf : ∀ c, Measurable (f c)) (M : ℕ) (x : Fin n → ℝ) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    Measurable fun a : Fin M → Fin n × ℝ => unfoldedAverage A f M x a c F :=
  (measurable_unfoldedAverage A f hf M c F).comp measurable_prodMk_left

private theorem reflectOnce_one_sub (z : ℝ) : reflectOnce (1 - z) = 1 - reflectOnce z := by
  unfold reflectOnce
  split_ifs <;> linarith

private theorem reflectOnce_mem {z : ℝ} (h0 : -1 ≤ z) (h1 : z ≤ 2) :
    reflectOnce z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold reflectOnce
  split_ifs <;> constructor <;> linarith

/-- The sign with which the displacement in the coordinate `k` of the current cube moves the
unfolded walk. -/
private noncomputable def moveSign (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (β : Fin n → Bool)
    (k : Fin n) : ℝ :=
  (if Even ⌊x (σ k)⌋ then 1 else -1) * if β k then -1 else 1

/-- One move of the walk by less than one, averaged over the face-choice number, is one move of the
unfolded walk followed by the average over the cubes incident to the crossed face, if any, when the
unfolded walk is on no integer level before and after the move. -/
private lemma lintegral_walkStep_eq_moveOp (A : FaceAtlas C) (Λ : C.Cell n → Cube n → ℝ≥0∞)
    (Γ : C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞) {F : Cube n ≃ᵢ Cube n}
    {σ : Equiv.Perm (Fin n)} {β : Fin n → Bool}
    (h : ∀ (u : Cube n) (k : Fin n), (F u).1 (σ k) = if β k then 1 - u.1 k else u.1 k)
    {x : Fin n → ℝ} {c : C.Cell n} {u : Cube n} (hx : ∀ k, ∀ z : ℤ, x k ≠ z)
    (hu : F u = foldPoint x) (k : Fin n) {δ : ℝ} (hδ : |δ| < 1)
    (hx' : ∀ z : ℤ, x (σ k) + moveSign x σ β k * δ ≠ z)
    (hΓ : ∀ c' F' u', F' u' = foldPoint (movePoint x (σ k, moveSign x σ β k * δ)) →
      Γ c' F' = Λ c' u') :
    ∫⁻ ξ, Λ (walkStep C A (stateOf c u) (k, δ, ξ)).1 (walkStep C A (stateOf c u) (k, δ, ξ)).2
        ∂(cond volume (Set.Ico (0 : ℝ) 1)) =
      moveOp A x (σ k, moveSign x σ β k * δ) Γ c F := by
  set ε := moveSign x σ β k with hε
  set e : ℝ := if Even ⌊x (σ k)⌋ then 1 else -1 with he
  set b : ℝ := if β k then -1 else 1 with hb
  have hε' : ε = e * b := rfl
  have he1 : e * e = 1 := by rw [he]; split_ifs <;> norm_num
  have habs : |ε * δ| < 1 := by
    have : |ε| = 1 := by
      rw [hε', he, hb]; split_ifs <;> norm_num
    rw [abs_mul, this, one_mul]; exact hδ
  obtain ⟨hf1, hf2, hf3⟩ := fold_add (hx (σ k)) habs hx'
  rw [← he, show e * (ε * δ) = b * δ by rw [hε']; linear_combination (b * δ) * he1] at hf1 hf2 hf3
  have huk : foldCoordinate (x (σ k)) = if β k then 1 - u.1 k else u.1 k := by
    rw [← h u k, hu]; rfl
  set z := u.1 k + δ with hz
  -- The unfolded coordinate is `z` or `1 - z`.
  have hz' : foldCoordinate (x (σ k)) + b * δ = if β k then 1 - z else z := by
    rw [huk, hb, hz]; split_ifs <;> ring
  rw [hz'] at hf1 hf2 hf3
  obtain ⟨hδ0, hδ1⟩ := abs_lt.1 hδ
  have huk01 := u.2 k
  have hmem : reflectOnce z ∈ Set.Icc (0 : ℝ) 1 :=
    reflectOnce_mem (by linarith [huk01.1]) (by linarith [huk01.2])
  have hcross : (⌊x (σ k) + ε * δ⌋ ≠ ⌊x (σ k)⌋) ↔ (z < 0 ∨ 1 < z) := by
    rw [hf2]
    split_ifs
    · constructor
      · rintro (h1 | h1)
        · right; linarith
        · left; linarith
      · rintro (h1 | h1)
        · right; linarith
        · left; linarith
    · rfl
  set v := moveCube u k δ with hv
  have hFv : F v = foldPoint (movePoint x (σ k, ε * δ)) := by
    ext i
    obtain ⟨i', rfl⟩ := σ.surjective i
    rw [h v i']
    change _ = foldCoordinate (movePoint x (σ k, ε * δ) (σ i'))
    by_cases hi : i' = k
    · subst hi
      have hvk : v.1 i' = reflectOnce z := by
        rw [hv]
        change Function.update (fun i => u.1 i) i' _ i' = _
        rw [Function.update_self, min_eq_left hmem.2, max_eq_right hmem.1]
      rw [hvk, movePoint, Function.update_self, hf1]
      split_ifs
      · rw [reflectOnce_one_sub]
      · rfl
    · have hvi : v.1 i' = u.1 i' := by
        rw [hv]
        change Function.update (fun i => u.1 i) k _ i' = _
        rw [Function.update_of_ne hi]
      rw [hvi, ← h u i', hu, movePoint, Function.update_of_ne (σ.injective.ne hi)]
      rfl
  have hprob : IsProbabilityMeasure (cond volume (Set.Ico (0 : ℝ) 1)) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  by_cases hc : z < 0 ∨ 1 < z
  · have hne := hcross.2 hc
    -- The crossed side of the current cube folds to the crossed side of the unfolded walk.
    set s' : Fin n × Bool := (k, decide (1 < z)) with hs'
    have hodd : decide (Odd (max ⌊x (σ k)⌋ ⌊x (σ k) + ε * δ⌋)) = xor (β k) (decide (1 < z)) := by
      rw [show decide (Odd (max ⌊x (σ k)⌋ ⌊x (σ k) + ε * δ⌋)) =
        decide (1 < if β k then 1 - z else z) from decide_eq_decide.2 (hf3 hne)]
      by_cases hβ : β k = true
      swap
      · simp [hβ]
      · simp only [hβ, ite_true, Bool.true_xor]
        rcases hc with h1 | h1
        · rw [decide_eq_true (by linarith), decide_eq_false (by linarith)]; rfl
        · rw [decide_eq_false (by linarith), decide_eq_true h1]; rfl
    have hpull : pullSide F (σ k, decide (Odd (max ⌊x (σ k)⌋ ⌊x (σ k) + ε * δ⌋))) = s' := by
      apply sideFace_injective n
      apply F.injective.image_injective
      rw [image_pullSide, hodd, hs', image_sideFace_of_perm h]
    have hstep : ∀ ξ, walkStep C A (stateOf c u) (k, δ, ξ) = crossTo A c s' ξ v := fun ξ => by
      rw [walkStep_eq, ite_eq_left hmem, ite_eq_left hc]
    have hop : moveOp A x (σ k, ε * δ) Γ c F =
        crossOp A (σ k, decide (Odd (max ⌊x (σ k)⌋ ⌊x (σ k) + ε * δ⌋))) Γ c F := by
      rw [moveOp_apply, ite_eq_right hne]
      split_ifs with h1
      · rw [decide_eq_true h1]
      · rw [decide_eq_false h1]
    rw [hop]
    unfold crossOp
    rw [hpull]
    simp only [hstep]
    refine (lintegral_choiceIndex (A.degree_pos (A.face c s')) fun j =>
      Λ (A.neighbor (A.face c s') j) ((A.identify c s' j).symm v)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => (hΓ _ _ _ ?_).symm
    change F (A.identify c s' j ((A.identify c s' j).symm v)) = _
    rw [IsometryEquiv.apply_symm_apply, hFv]
  · have hstep : ∀ ξ, walkStep C A (stateOf c u) (k, δ, ξ) = stateOf c v := fun ξ => by
      rw [walkStep_eq, ite_eq_left hmem, ite_eq_right hc]
    have heq : ⌊x (σ k) + ε * δ⌋ = ⌊x (σ k)⌋ := by
      by_contra hne; exact hc (hcross.1 hne)
    rw [moveOp_apply, ite_eq_left heq, hΓ c F v hFv]
    simp only [hstep, lintegral_const, measure_univ, mul_one]
    rfl

/-- For `h > 0`, the uniform law on `(-h, h)` is a probability measure. -/
private lemma isProbabilityMeasure_displacement {h : ℝ} (h0 : 0 < h) :
    IsProbabilityMeasure (cond volume (Set.Ioo (-h) h)) :=
  cond_isProbabilityMeasure_of_finite (by simp; linarith) (by simp)

private lemma isProbabilityMeasure_choice :
    IsProbabilityMeasure (cond volume (Set.Ico (0 : ℝ) 1)) :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

private lemma isProbabilityMeasure_coordinate (hn : 0 < n) :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- For `n > 0` and `h > 0`, the law `stepLaw n h` of the coordinate and the displacement of one
move is a probability measure. -/
theorem isProbabilityMeasure_stepLaw (hn : 0 < n) {h : ℝ} (h0 : 0 < h) :
    IsProbabilityMeasure (stepLaw n h) := by
  have := isProbabilityMeasure_coordinate hn
  have := isProbabilityMeasure_displacement h0
  unfold stepLaw
  infer_instance

private theorem isProbabilityMeasure_inputLaw (hn : 0 < n) {h : ℝ} (h0 : 0 < h) :
    IsProbabilityMeasure (inputLaw n h) := by
  have := isProbabilityMeasure_coordinate hn
  have := isProbabilityMeasure_displacement h0
  have := isProbabilityMeasure_choice
  unfold inputLaw
  infer_instance

private lemma lintegral_uniformOn_univ (g : Fin n → ℝ≥0∞) :
    ∫⁻ k, g k ∂(uniformOn (Set.univ : Set (Fin n))) = (n : ℝ≥0∞)⁻¹ * ∑ k, g k := by
  rw [lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uniformOn_univ, mul_comm]
  simp

private theorem lintegral_stepLaw (hn : 0 < n) {h : ℝ} (h0 : 0 < h) {g : Fin n × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ a, g a ∂(stepLaw n h) =
      (n : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ δ, g (k, δ) ∂(cond volume (Set.Ioo (-h) h)) := by
  have := isProbabilityMeasure_coordinate hn
  have := isProbabilityMeasure_displacement h0
  unfold stepLaw
  rw [lintegral_prod _ hg.aemeasurable, lintegral_uniformOn_univ]

private theorem lintegral_inputLaw (hn : 0 < n) {h : ℝ} (h0 : 0 < h) {g : Fin n × ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ a, g a ∂(inputLaw n h) =
      (n : ℝ≥0∞)⁻¹ * ∑ k, ∫⁻ δ, ∫⁻ ξ, g (k, δ, ξ) ∂(cond volume (Set.Ico (0 : ℝ) 1))
        ∂(cond volume (Set.Ioo (-h) h)) := by
  have := isProbabilityMeasure_coordinate hn
  have := isProbabilityMeasure_displacement h0
  have := isProbabilityMeasure_choice
  unfold inputLaw
  rw [lintegral_prod _ hg.aemeasurable, lintegral_uniformOn_univ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact lintegral_prod (fun p => g (k, p)) (hg.comp measurable_prodMk_left).aemeasurable

private lemma lintegral_displacement_neg {h : ℝ} (g : ℝ → ℝ≥0∞) :
    ∫⁻ δ, g (-δ) ∂(cond volume (Set.Ioo (-h) h)) = ∫⁻ δ, g δ ∂(cond volume (Set.Ioo (-h) h)) := by
  unfold ProbabilityTheory.cond
  rw [lintegral_smul_measure, lintegral_smul_measure, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_neg_eq_self (μ := volume) ((Set.Ioo (-h) h).indicator g)]
  congr 2
  funext δ
  have : -δ ∈ Set.Ioo (-h) h ↔ δ ∈ Set.Ioo (-h) h := by
    simp only [Set.mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hδ : δ ∈ Set.Ioo (-h) h
  · rw [Set.indicator_of_mem hδ, Set.indicator_of_mem (this.2 hδ)]
  · rw [Set.indicator_of_notMem hδ, Set.indicator_of_notMem fun h' => hδ (this.1 h')]

/-- For a σ-finite measure `μ` and a measurable function `G` of `M + 1` variables with values in
`[0, ∞]`, the integral of `G` against the product of `M + 1` copies of `μ` is the integral over the
first variable of the integral over the other `M` variables. -/
theorem lintegral_pi_succ {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {M : ℕ}
    {G : (Fin (M + 1) → α) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ a, G a ∂(Measure.pi fun _ => μ) =
      ∫⁻ a₀, ∫⁻ b, G (Fin.cons a₀ b) ∂(Measure.pi fun _ : Fin M => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ) 0).symm
  rw [← h.lintegral_comp hG]
  refine (lintegral_prod (fun p => G ((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p))
    (hG.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a₀ => lintegral_congr fun b => ?_
  congr 1
  exact Fin.insertNth_zero' a₀ b

private lemma lintegral_moveOp {β : Type*} [MeasurableSpace β] (μ : Measure β) (A : FaceAtlas C)
    (x : Fin n → ℝ) (a : Fin n × ℝ) (G : β → C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞)
    (hG : ∀ c F, Measurable fun b => G b c F) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    ∫⁻ b, moveOp A x a (G b) c F ∂μ = moveOp A x a (fun c' F' => ∫⁻ b, G b c' F' ∂μ) c F := by
  obtain ⟨k, δ⟩ := a
  have hop : ∀ s, ∫⁻ b, crossOp A s (G b) c F ∂μ =
      crossOp A s (fun c' F' => ∫⁻ b, G b c' F' ∂μ) c F := fun s => by
    unfold crossOp
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hG _ _),
      lintegral_finsetSum _ fun j _ => hG _ _]
  simp only [moveOp_apply]
  split_ifs
  · rfl
  · exact hop _
  · exact hop _

private lemma measurable_moveOp_right (A : FaceAtlas C) (x : Fin n → ℝ)
    (Γ : (Fin n → ℝ) → C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞)
    (hΓ : ∀ c F, Measurable fun x' => Γ x' c F) (c : C.Cell n) (F : Cube n ≃ᵢ Cube n) :
    Measurable fun a₀ : Fin n × ℝ => moveOp A x a₀ (Γ (movePoint x a₀)) c F := by
  have h1 := measurable_moveOp A (β := Unit) (fun p => Γ p.1)
    (fun c' F' => (hΓ c' F').comp measurable_fst) c F
  have h2 : Measurable fun a₀ : Fin n × ℝ => (((x, ()) : (Fin n → ℝ) × Unit), a₀) :=
    measurable_const.prodMk measurable_id
  exact h1.comp h2

private lemma measurable_walkStep_right (A : FaceAtlas C) (Λ : C.Cell n → Cube n → ℝ≥0∞)
    (hΛ : ∀ c, Measurable (Λ c)) (c : C.Cell n) (u : Cube n) :
    Measurable fun a₀ : Fin n × ℝ × ℝ =>
      Λ (walkStep C A (stateOf c u) a₀).1 (walkStep C A (stateOf c u) a₀).2 := by
  have h1 := measurable_comp_walkStep A (β := Unit) (fun c' q => Λ c' q.1)
    (fun c' => (hΛ c').comp measurable_fst) c
  have h2 : Measurable fun a₀ : Fin n × ℝ × ℝ => (((u, ()) : Cube n × Unit), a₀) :=
    measurable_const.prodMk measurable_id
  exact h1.comp h2

/-- Let `n > 0` and `0 < h < 1`, let `f c` be a measurable function on the unit cube with values in
`[0, ∞]` for every top cell `c`, and let the frame `F` map the point `u` of the cube to the folded
image of a point `x` of `ℝⁿ` that has no integer coordinate. For `M` independent moves with
displacements uniform on `(-h, h)`, the expectation of `f` at the state of the walk on the complex
that starts in the cell `c` at `u` equals the expectation, over the `M` moves of the unfolded walk
from `x`, of `unfoldedAverage` at the cell `c` with frame `F`. -/
theorem lintegral_walkState (hn : 0 < n) (A : FaceAtlas C) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (f : C.Cell n → Cube n → ℝ≥0∞) (hf : ∀ c, Measurable (f c)) (M : ℕ) (c : C.Cell n)
    (F : Cube n ≃ᵢ Cube n) (u : Cube n) (x : Fin n → ℝ) (hx : ∀ k, ∀ z : ℤ, x k ≠ z)
    (hu : F u = foldPoint x) :
    ∫⁻ a, f (walkState A M (stateOf c u) a).1 (walkState A M (stateOf c u) a).2
        ∂(Measure.pi fun _ : Fin M => inputLaw n h) =
      ∫⁻ a, unfoldedAverage A f M x a c F ∂(Measure.pi fun _ : Fin M => stepLaw n h) := by
  have := isProbabilityMeasure_stepLaw hn h0
  have := isProbabilityMeasure_inputLaw hn h0
  have := isProbabilityMeasure_choice
  have := isProbabilityMeasure_displacement h0
  induction M generalizing c F u x with
  | zero =>
    simp only [lintegral_const, measure_univ, mul_one, unfoldedAverage, walkState,
      unfoldedCrossings, unfoldedPosition, recordOp, List.foldr_nil]
    rw [← hu, F.symm_apply_apply]
    rfl
  | succ M ih =>
    obtain ⟨σ, β, hσ⟩ := exists_perm_reflection F
    set Λ : C.Cell n → Cube n → ℝ≥0∞ := fun c' u' =>
      ∫⁻ b, f (walkState A M (stateOf c' u') b).1 (walkState A M (stateOf c' u') b).2
        ∂(Measure.pi fun _ : Fin M => inputLaw n h) with hΛ
    set Γ : (Fin n → ℝ) → C.Cell n → (Cube n ≃ᵢ Cube n) → ℝ≥0∞ := fun x' c' F' =>
      ∫⁻ b, unfoldedAverage A f M x' b c' F' ∂(Measure.pi fun _ : Fin M => stepLaw n h) with hΓ
    have hΛm : ∀ c', Measurable (Λ c') := fun c' =>
      (measurable_comp_walkState_prod A f hf M c').lintegral_prod_right'
    have hΓm : ∀ c' F', Measurable fun x' => Γ x' c' F' := fun c' F' =>
      (measurable_unfoldedAverage A f hf M c' F').lintegral_prod_right'
    have hΛs := measurable_walkStep_right A Λ hΛm c u
    set g : Fin n × ℝ → ℝ≥0∞ := fun a₀ => moveOp A x a₀ (Γ (movePoint x a₀)) c F with hg
    have hgm : Measurable g := measurable_moveOp_right A x Γ hΓm c F
    have hL : ∫⁻ a, f (walkState A (M + 1) (stateOf c u) a).1
        (walkState A (M + 1) (stateOf c u) a).2
        ∂(Measure.pi fun _ : Fin (M + 1) => inputLaw n h) =
        ∫⁻ a₀, Λ (walkStep C A (stateOf c u) a₀).1 (walkStep C A (stateOf c u) a₀).2
          ∂(inputLaw n h) := by
      rw [lintegral_pi_succ _ (measurable_comp_walkState A f hf (M + 1) (stateOf c u))]
      refine lintegral_congr fun a₀ => lintegral_congr fun b => ?_
      rw [walkState, Fin.cons_zero, Fin.tail_cons]
      rfl
    have hR : ∫⁻ a, unfoldedAverage A f (M + 1) x a c F
        ∂(Measure.pi fun _ : Fin (M + 1) => stepLaw n h) = ∫⁻ a₀, g a₀ ∂(stepLaw n h) := by
      rw [lintegral_pi_succ _ (measurable_unfoldedAverage_right A f hf (M + 1) x c F)]
      refine lintegral_congr fun a₀ => ?_
      simp only [unfoldedAverage_succ, Fin.cons_zero, Fin.tail_cons]
      exact lintegral_moveOp _ A x a₀ (fun b => unfoldedAverage A f M (movePoint x a₀) b)
        (fun c' F' => measurable_unfoldedAverage_right A f hf M _ c' F') c F
    rw [hL, hR, lintegral_inputLaw hn h0 hΛs, lintegral_stepLaw hn h0 hgm]
    congr 1
    rw [← Equiv.sum_comp σ fun k => ∫⁻ δ, g (k, δ) ∂(cond volume (Set.Ioo (-h) h))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsign : ∫⁻ δ, g (σ k, moveSign x σ β k * δ) ∂(cond volume (Set.Ioo (-h) h)) =
        ∫⁻ δ, g (σ k, δ) ∂(cond volume (Set.Ioo (-h) h)) := by
      have : moveSign x σ β k = 1 ∨ moveSign x σ β k = -1 := by
        unfold moveSign; split_ifs <;> norm_num
      rcases this with h2 | h2
      · simp only [h2, one_mul]
      · simp only [h2, neg_one_mul]
        exact lintegral_displacement_neg fun δ => g (σ k, δ)
    rw [← hsign]
    refine lintegral_congr_ae ?_
    have hae1 : ∀ᵐ δ ∂(cond volume (Set.Ioo (-h) h)), δ ∈ Set.Ioo (-h) h :=
      ae_cond_mem measurableSet_Ioo
    have hae2 : ∀ᵐ δ ∂(cond volume (Set.Ioo (-h) h)),
        ∀ z : ℤ, x (σ k) + moveSign x σ β k * δ ≠ z := by
      have hsm : moveSign x σ β k ≠ 0 := by unfold moveSign; split_ifs <;> norm_num
      refine ae_all_iff.2 fun z => ?_
      refine (cond_absolutelyContinuous).ae_le ?_
      have hsub : {δ : ℝ | ¬ x (σ k) + moveSign x σ β k * δ ≠ z} ⊆
          {(z - x (σ k)) / moveSign x σ β k} := fun δ hδ => by
        simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hδ
        rw [Set.mem_singleton_iff, eq_div_iff hsm]
        linarith
      exact measure_mono_null hsub (measure_singleton _)
    filter_upwards [hae1, hae2] with δ h2 h3
    refine lintegral_walkStep_eq_moveOp A Λ _ hσ hx hu k ?_ h3 fun c' F' u' h4 => ?_
    · rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]
    · refine (ih c' F' u' _ (fun i z => ?_) h4).symm
      by_cases hi : i = σ k
      · subst hi; rw [movePoint, Function.update_self]; exact h3 z
      · rw [movePoint, Function.update_of_ne hi]; exact hx i z

end WantedExt.Biology.CubicalRandomWalkWanted
