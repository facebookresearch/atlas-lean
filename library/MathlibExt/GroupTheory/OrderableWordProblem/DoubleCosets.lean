/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderableWordProblem.MachineCharts
public import Mathlib.GroupTheory.FreeGroup.Basic
import MathlibExt.GroupTheory.OrderableWordProblem.ColoredShifts
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Group
import Mathlib.Computability.Reduce

/-!
# Testing a product of two finitely generated subgroups

In a square of a free group the first subgroup contains the diagonal. Modulo
the corresponding congruence, conjugation by a rule letter transports a lamp
along its chart. The second subgroup supplies rule letters and the terminal lamp.
A permutation representation separates every marked lamp from their product.
-/

noncomputable section

namespace MathlibExt.GroupTheory.OrderableWordProblem

section Shifts

variable {K G H : Type} [Finite K] [Group G] [Group H]

private def word (b : K → G) (v : K → ℤ) : G :=
  letI := Fintype.ofFinite K
  (Finset.univ.toList.map fun i => b i ^ v i).prod

private lemma word_zero (b : K → G) : word b 0 = 1 := by
  apply List.prod_eq_one
  intro y h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  simp

private lemma word_single [DecidableEq K] (b : K → G) (i : K) (z : ℤ) :
    word b (Pi.single i z) = b i ^ z := by
  let _ := Fintype.ofFinite K
  suffices ∀ l : List K, l.Nodup → i ∈ l →
      (l.map fun j => b j ^ (Pi.single i z : K → ℤ) j).prod = b i ^ z by
    exact this (Finset.univ : Finset K).toList (Finset.nodup_toList _) (by simp)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hn hi
    rw [List.map_cons, List.prod_cons]
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [Pi.single_eq_same, mul_eq_left]
      apply List.prod_eq_one
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [hji]
    · have hai : a ≠ i := by rintro rfl; contradiction
      simp [hai, ih hl hi]

-- The chosen spelling is additive after mapping to commuting shifts.
private lemma word_add (b : K → G) (π : G →* H) (hc : ∀ i j, Commute (π (b i)) (π (b j)))
    (v w : K → ℤ) : π (word b (v + w)) = π (word b v) * π (word b w) := by
  let _ := Fintype.ofFinite K
  simp only [word, map_list_prod, List.map_map, Function.comp_def, map_zpow, Pi.add_apply]
  induction (Finset.univ : Finset K).toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [zpow_add]
    apply Commute.mul_mul_mul_comm
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact (hc i j).zpow_zpow _ _

private lemma basis [DecidableEq K] (a b : (K → ℤ) → G)
    (ha : ∀ v w, a (v + w) = a v * a w) (hb : ∀ v w, b (v + w) = b v * b w)
    (he : ∀ i, a (Pi.single i 1) = b (Pi.single i 1)) (v : K → ℤ) : a v = b v := by
  have hz : a 0 = b 0 := by
    have h (f : (K → ℤ) → G) (hf : ∀ v w, f (v + w) = f v * f w) : f 0 = 1 := by
      simpa using (hf 0 0).symm
    rw [h a ha, h b hb]
  induction v using Pi.single_induction with
  | zero => exact hz
  | add x y hx hy => rw [ha, hb, hx, hy]
  | single i m =>
    induction m using Int.induction_on with
    | zero => simpa using hz
    | succ n ih => rw [Pi.single_add, ha, hb, he, ih]
    | pred n ih =>
      apply mul_right_cancel (b := a (Pi.single i 1))
      rw [← ha, he, ← hb, ← Pi.single_add, sub_add_cancel, ih]

end Shifts

section Congruence

variable {F : Type} [Group F] (J : Subgroup (F × F)) (hd : ∀ x, (x, x) ∈ J)

private def kernel : Subgroup F := J.comap (MonoidHom.inl F F)

include hd

private lemma normal : (kernel J).Normal := by
  constructor
  intro a ha b
  change (b * a * b⁻¹, 1) ∈ J
  change (a, 1) ∈ J at ha
  simpa using J.mul_mem (J.mul_mem (hd b) ha) (J.inv_mem (hd b))

private lemma pair_iff [(kernel J).Normal] (x y : F) :
    (x, y) ∈ J ↔ QuotientGroup.mk' (kernel J) x = QuotientGroup.mk' (kernel J) y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  change (x, y) ∈ J ↔ (QuotientGroup.mk (x * y⁻¹) : F ⧸ kernel J) = 1
  rw [QuotientGroup.eq_one_iff]
  change (x, y) ∈ J ↔ (x * y⁻¹, 1) ∈ J
  constructor
  · intro hz
    simpa using J.mul_mem hz (J.inv_mem (hd y))
  · intro hz
    simpa [mul_assoc] using J.mul_mem hz (hd y)

end Congruence

namespace ChartSystem

variable (s : ChartSystem)

private abbrev Letters := s.K ⊕ s.Q ⊕ s.R
private abbrev F := FreeGroup (Letters s)
private abbrev Vec := s.K → ℤ
private def b (i : s.K) : F s := FreeGroup.of (.inl i)
private def x (q : s.Q) : F s := FreeGroup.of (.inr (.inl q))
private def t (r : s.R) : F s := FreeGroup.of (.inr (.inr r))
private def X (q : s.Q) (v : Vec s) : F s :=
  word (b s) v * x s q * (word (b s) v)⁻¹

private abbrev JBasis :=
  Letters s ⊕ (s.K × s.K) ⊕ s.R ⊕ (Σ r, (s.chart r).I)

local instance indexDec (r : s.R) : DecidableEq (s.chart r).I := Classical.typeDecidableEq _

private def pairs : JBasis s → F s × F s
  | .inl a => (FreeGroup.of a, FreeGroup.of a)
  | .inr (.inl (i, j)) => (b s i * b s j, b s j * b s i)
  | .inr (.inr (.inl r)) =>
    (t s r * X s (s.src r) (s.chart r).u * (t s r)⁻¹, X s (s.dst r) (s.chart r).v)
  | .inr (.inr (.inr ⟨r, i⟩)) =>
    (t s r * word (b s) ((s.chart r).h (Pi.single i 1)) * (t s r)⁻¹,
      word (b s) ((s.chart r).k (Pi.single i 1)))

private def right : Option s.R → F s
  | none => x s s.stop
  | some r => t s r

private abbrev J := (FreeGroup.lift (pairs s)).range
private abbrev D := (FreeGroup.lift (right s)).range

private lemma memJ (a : JBasis s) : pairs s a ∈ J s :=
  ⟨FreeGroup.of a, FreeGroup.lift_apply_of⟩

private lemma memD (a : Option s.R) : right s a ∈ D s :=
  ⟨FreeGroup.of a, FreeGroup.lift_apply_of⟩

private lemma diagonal (w : F s) : (w, w) ∈ J s := by
  induction w using FreeGroup.induction_on with
  | one => exact (J s).one_mem
  | of i => exact memJ s (.inl i)
  | inv_of i h => exact (J s).inv_mem h
  | mul a b ha hb => exact (J s).mul_mem ha hb

private def hit (w : F s) := ∃ d ∈ D s, (w, d) ∈ J s

private lemma transport {G : Type} [Group G] (π : F s →* G)
    (hp : ∀ a ∈ J s, π a.1 = π a.2) (r : s.R) (z : (s.chart r).I → ℤ) :
    π (t s r) * π (X s (s.src r) ((s.chart r).u + (s.chart r).h z)) * (π (t s r))⁻¹ =
    π (X s (s.dst r) ((s.chart r).v + (s.chart r).k z)) := by
  classical
  let B := fun v => π (word (b s) v)
  have add : ∀ v w, B (v + w) = B v * B w := by
    apply word_add
    intro i j
    have e := hp _ (memJ s (.inr (.inl (i, j))))
    simpa only [pairs, map_mul, Commute, SemiconjBy] using e
  let c := s.chart r
  let g := π (t s r)
  have hs : g * B (c.h z) * g⁻¹ = B (c.k z) := by
    refine basis (fun u => g * B (c.h u) * g⁻¹) (fun u => B (c.k u)) ?_ ?_ ?_ z
    · intro a b
      simp [map_add, add, mul_assoc]
    · intro a b
      rw [map_add, add]
    · intro i
      have e := hp _ (memJ s (.inr (.inr (.inr ⟨r, i⟩))))
      simpa only [pairs, map_mul, map_inv] using e
  have hx : g * π (X s (s.src r) c.u) * g⁻¹ = π (X s (s.dst r) c.v) := by
    simpa only [pairs, map_mul, map_inv] using hp _ (memJ s (.inr (.inr (.inl r))))
  have move (q : s.Q) (v w : Vec s) :
      π (X s q (v + w)) = B w * π (X s q v) * (B w)⁻¹ := by
    rw [add_comm]
    simp only [X, map_mul, map_inv, show π (word (b s) (w + v)) = B w * B v from add w v]
    unfold B
    group
  rw [move, move (s.dst r), ← hs, ← hx]
  unfold g c
  group

private lemma hit_step (r : s.R) (z : (s.chart r).I → ℤ) :
    hit s (X s (s.src r) ((s.chart r).u + (s.chart r).h z)) ↔
    hit s (X s (s.dst r) ((s.chart r).v + (s.chart r).k z)) := by
  have := normal (J s) (diagonal s)
  let π := QuotientGroup.mk' (kernel (J s))
  let H := (D s).map π
  have eq (w : F s) : hit s w ↔ π w ∈ H := by
    simp only [hit, pair_iff (J s) (diagonal s), H, Subgroup.mem_map, π, eq_comm]
  have ht : π (t s r) ∈ H := ⟨_, memD s (some r), rfl⟩
  have h := transport s π (fun a ha => (pair_iff (J s) (diagonal s) a.1 a.2).mp ha) r z
  rw [eq, eq, ← h, H.mul_mem_cancel_right (H.inv_mem ht), H.mul_mem_cancel_left ht]

private abbrev Space := World s.Q (Vec s)
private def color : Space s → Bool := tint (flag s.mark)

private lemma action_exists :
    ∃ ρ : F s →* Equiv.Perm (Space s),
      (∀ a ∈ J s, ρ a.1 = ρ a.2) ∧ (∀ d ∈ D s, ∀ y, color s (ρ d y) = color s y) ∧
      ∀ q v, ρ (X s q v) = lamp q v := by
  classical
  choose e ec et el using fun r =>
    exists_chart_permutation s.mark (s.src r) (s.dst r)
    (s.chart r).u (s.chart r).v (s.chart r).h (s.chart r).k
    (s.chart r).hinj (s.chart r).kinj (s.stable r)
  let ρ : F s →* Equiv.Perm (Space s) :=
    FreeGroup.lift (Sum.elim (fun i => shift (Pi.single i 1)) (Sum.elim (fun q => lamp q 0) e))
  have hb (i) : ρ (b s i) = shift (Pi.single i 1) := by
    simp [ρ, b]
  have hx (q) : ρ (x s q) = lamp q 0 := by simp [ρ, x]
  have ht (r) : ρ (t s r) = e r := by simp [ρ, t]
  have add (v w : Vec s) : (shift (v + w) : Equiv.Perm (Space s)) = shift v * shift w := by
    apply Equiv.ext
    intro y
    simp [shift, add_assoc, add_comm w v]
  have hw (v : Vec s) : ρ (word (b s) v) = shift v := by
    refine basis (fun v => ρ (word (b s) v)) shift (word_add _ ρ ?_) add ?_ v
    · intro i j
      rw [hb, hb]
      exact show _ * _ = _ * _ by rw [← add, ← add, add_comm]
    · intro i
      rw [word_single, zpow_one, hb]
  have lamps (q v) : ρ (X s q v) = lamp q v := by
    rw [X, map_mul, map_mul, map_inv, hw, hx, shift_conj_lamp]
  refine ⟨ρ, ?_, ?_, lamps⟩
  · intro a ha
    rw [J, FreeGroup.range_lift_eq_closure] at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      rcases i with i | ⟨i, j⟩ | r | ⟨r, i⟩
      · rfl
      · simp only [pairs, map_mul, hb, ← add, add_comm]
      · simp only [pairs, map_mul, map_inv, ht, lamps, el]
      · simp only [pairs, map_mul, map_inv, ht, hw, et]
    | one => rfl
    | mul a b _ _ ha hb' => simp [ha, hb']
    | inv a _ ha => simp [ha]
  · intro d hd
    rw [D, FreeGroup.range_lift_eq_closure] at hd
    induction hd using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨_ | r, rfl⟩ := ha
      · rw [right, hx]
        exact (lamp_preserves_iff s.mark _ _).mpr s.terminal
      · rw [right, ht]
        exact ec r
    | one => simp
    | mul a b _ _ ha hb' => simp [ha, hb']
    | inv a _ ha =>
      intro y
      simpa using (ha ((ρ a).symm y)).symm

private lemma test (n : ℕ) :
    hit s (X s s.start (Pi.single s.input (address n : ℤ))) ↔
      s.mark s.start (Pi.single s.input (address n : ℤ)) = false := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨ρ, hj, hc, lamps⟩ := action_exists s
    apply (lamp_preserves_iff _ _ _).mp
    rw [← lamps, show ρ (X s s.start (Pi.single s.input (address n : ℤ))) = ρ d from hj _ h]
    exact hc d hd
  · apply s.accepts (fun q v => hit s (X s q v)) _ (hit_step s) n
    simp only [X, word_zero, one_mul, inv_one, mul_one]
    exact ⟨_, memD s none, diagonal s _⟩

end ChartSystem

/-- There are finite alphabets `A`, `C`, `E`, homomorphisms `j` and `d` from the free
groups on `C` and `E` to the square of the free group on `A`, and letters `b`, `x` of
`A` such that membership of `(b^m x b^(-m), 1)` in the product of the images of
`j` and `d` is not computable as a predicate of `n`, where `m = address n`. -/
public theorem exists_double_coset_test :
    ∃ (A C E : Type) (_ : Finite A) (_ : Finite C) (_ : Finite E)
      (j : FreeGroup C →* FreeGroup A × FreeGroup A)
      (d : FreeGroup E →* FreeGroup A × FreeGroup A) (b x : A),
      ¬ ComputablePred (fun n => ∃ c e,
        (FreeGroup.of b ^ address n * FreeGroup.of x * (FreeGroup.of b ^ address n)⁻¹, 1) =
          j c * d e) := by
  obtain ⟨s⟩ := exists_chartSystem
  let j := FreeGroup.lift (s.pairs)
  let d := (MonoidHom.inl s.F s.F).comp (FreeGroup.lift s.right)
  refine ⟨s.Letters, s.JBasis, Option s.R, inferInstance, inferInstance, inferInstance, j, d,
    .inl s.input, .inr (.inl s.start), ?_⟩
  intro hc
  apply s.hard
  apply ComputablePred.computable_of_manyOneReducible _ hc
  refine ⟨id, Computable.id, fun n => ?_⟩
  dsimp only [id]
  rw [← s.test, ChartSystem.X, word_single, zpow_natCast]
  let w := s.b s.input ^ address n * s.x s.start * (s.b s.input ^ address n)⁻¹
  change s.hit w ↔ ∃ c e, (w, 1) = j c * d e
  constructor
  · rintro ⟨u, ⟨e, rfl⟩, hu⟩
    let v := FreeGroup.lift s.right e
    have h : (w * v⁻¹, 1) ∈ s.J := by
      simpa [v] using s.J.mul_mem hu (s.J.inv_mem (s.diagonal v))
    obtain ⟨c, he⟩ := h
    refine ⟨c, e, ?_⟩
    change (w, 1) = j c * (v, 1)
    rw [show j c = _ from he]
    simp
  · rintro ⟨c, e, h⟩
    let v := FreeGroup.lift s.right e
    change (w, 1) = j c * (v, 1) at h
    have hj : (w * v⁻¹, 1) ∈ s.J := by
      have e' : j c = (w, 1) * (v, 1)⁻¹ := eq_mul_inv_iff_mul_eq.mpr h.symm
      simpa using (show (w, 1) * (v, 1)⁻¹ ∈ s.J from ⟨c, e'⟩)
    exact ⟨v, ⟨e, rfl⟩, by simpa using s.J.mul_mem hj (s.diagonal v)⟩

end MathlibExt.GroupTheory.OrderableWordProblem
