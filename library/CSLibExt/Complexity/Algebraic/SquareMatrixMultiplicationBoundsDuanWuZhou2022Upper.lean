/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Asymptotics
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsLeGallUrrutia2018Lower
import CSLibExt.Complexity.Algebraic.MatrixMultiplicationTensorBatches
import Mathlib.Tactic.Linarith

/-!
# The Duan–Wu–Zhou upper bound for the square matrix multiplication exponent

The bound was first proved by R. Duan, H. Wu and R. Zhou, "Faster matrix multiplication via
asymmetric hashing" (FOCS 2023, arXiv:2210.10173). This formalisation makes no claim of
independence or priority.
It uses the fourth power of the Coppersmith–Winograd tensor.

`CyclicProducts.Internal.Certificate` checks the integer tables. `Charges` uses
tag equalities forced by zero components to transfer conditional charges across
compatible crossed assignments. `Selection` applies these tests one round at a time,
passing the required inventory between rounds. `Asymptotics` accounts for all losses.

The first face of each rectangular product is kept intact. We cover the gaps
on the other two by simultaneous translations. Three cyclic orientations give
a square batch, and the arithmetic-circuit bound follows by recursion.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic

open MatrixMultiplicationExponent MatrixMultiplicationTensor Finset
open DualMatrixMultiplicationBoundsWanted

universe u

noncomputable section
namespace CyclicProducts.Internal

private abbrev Target : ℝ := 2371866 / 1000000
private abbrev Tape (N : ℕ) := Fin N → Fin 7

private def Reads {N t a b c : ℕ} (L : Face t a b → Tape N) (M : Face t b c → Tape N)
    (D : Face t c a → Tape N) (U : Set (Face t b c)) (V : Set (Face t c a)) : Prop :=
  ∀ x y z, y ∈ U → z ∈ V →
    ((∀ i, LeGallUrrutia.Accept (L x i) (M y i) (D z i)) ↔ Triangle x y z)

private def cost (N r : ℕ) := (2 ^ r - 1) * ((7 * N + 1) * 7 ^ N)

private def Scheme : Prop :=
  ∃ N t a b c r : ℕ, 0 < t ∧ 2 ≤ a * b * c ∧
    ∃ (L : Face t a b → Tape N) (M : Face t b c → Tape N) (D : Face t c a → Tape N)
      (U : Set (Face t b c)) (V : Set (Face t c a)),
      Reads L M D U V ∧
      (t * a * b * c) * (gaps U V) ^ r < (t * a * b * c) ^ r ∧
      ((cost N r : ℝ) ^ 3 + (t : ℝ) ^ 3) <
        (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) ^ Target

open scoped Classical in
private def Rep (F : Type u) [Field F] (t a b c R : ℕ) : Prop :=
  ∃ f : Fin R → RankOneTrilinearTerm F (Face t a b) (Face t b c) (Face t c a),
    ∀ x y z, (if Triangle x y z then (1 : F) else 0) = ∑ i, (f i).eval x y z

section Filling

variable {t a b c N : ℕ}

open scoped Classical in
private def rectangle (S : Set (Face t b c)) (T : Set (Face t c a)) : Finset (Point t a b c) :=
  univ.filter fun p => mid p ∈ S ∧ last p ∈ T

open scoped Classical in
private def Partial (F : Type u) [Field F] (S : Set (Face t b c)) (T : Set (Face t c a))
    (R : ℕ) : Prop :=
  ∃ f : Fin R → RankOneTrilinearTerm F (Face t a b) (Face t b c) (Face t c a),
    ∀ x y z, (if y ∈ S ∧ z ∈ T ∧ Triangle x y z then (1 : F) else 0) = ∑ i, (f i).eval x y z

private theorem partial_of_reading (F : Type u) [Field F] [Infinite F]
    {L : Face t a b → Tape N} {M : Face t b c → Tape N} {D : Face t c a → Tape N}
    {U : Set (Face t b c)} {V : Set (Face t c a)} (h : Reads L M D U V) :
    Partial F U V ((7 * N + 1) * 7 ^ N) := by
  classical
  obtain ⟨f, hf⟩ := LeGallUrrutia.cw_power_decomposition (F := F) 5 (by decide) N
  refine ⟨fun i => ⟨fun x => (f i).left (L x),
    fun y => if y ∈ U then (f i).middle (M y) else 0,
    fun z => if z ∈ V then (f i).right (D z) else 0⟩, fun x y z => ?_⟩
  by_cases hy : y ∈ U
  · by_cases hz : z ∈ V
    · have e := hf (L x) (M y) (D z)
      unfold LeGallUrrutia.cwPow at e
      simp_rw [LeGallUrrutia.cw_digit] at e
      rw [Fintype.prod_boole] at e
      simp only [hy, hz, true_and, ↓reduceIte, RankOneTrilinearTerm.eval]
      refine Eq.trans ?_ e
      have w := h x y z hy hz
      split_ifs <;> first | rfl | tauto
    · simp [hz, RankOneTrilinearTerm.eval]
  · simp [hy, RankOneTrilinearTerm.eval]

private theorem Partial.merge {F : Type u} [Field F] {R P : ℕ}
    {S U : Set (Face t b c)} {T V : Set (Face t c a)}
    (one : Partial F (S ∩ U) (T ∩ V) R) (two : Partial F (S \ U) T P)
    (three : Partial F (S ∩ U) (T \ V) P) : Partial F S T (R + (P + P)) := by
  classical
  obtain ⟨f, hf⟩ := one
  obtain ⟨g, hg⟩ := two
  obtain ⟨j, hj⟩ := three
  refine ⟨Fin.append f (Fin.append g j), fun x y z => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← hf, ← hg, ← hj]
  by_cases sy : y ∈ S <;> by_cases uy : y ∈ U <;> by_cases tz : z ∈ T <;>
    by_cases vz : z ∈ V <;> simp [sy, uy, tz, vz]

private theorem small_shift {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (r : ℕ)
    (h : A.card * B.card ^ (r + 1) < Fintype.card G ^ (r + 1)) :
    ∃ v : G, #{p ∈ A | v + p ∈ B} * B.card ^ r < Fintype.card G ^ r := by
  have count : ∑ v : G, #{p ∈ A | v + p ∈ B} = A.card * B.card := by
    simp_rw [card_eq_sum_ones (filter _ A), sum_filter]
    rw [sum_comm]
    refine sum_const_nat fun p _ => ?_
    refine (Equiv.sum_comp (Equiv.addRight p) (fun q => if q ∈ B then (1 : ℕ) else 0)).trans ?_
    simp
  have eq : ∑ v : G, (#{p ∈ A | v + p ∈ B} * B.card ^ r) < ∑ _ : G, Fintype.card G ^ r := by
    rw [← sum_mul, count, sum_const, card_univ, smul_eq_mul, mul_assoc, ← pow_succ', ← pow_succ']
    exact h
  obtain ⟨v, _, hv⟩ := exists_lt_of_sum_lt eq
  exact ⟨v, hv⟩

variable [NeZero t] [NeZero a] [NeZero b] [NeZero c]

omit [NeZero t] [NeZero a] [NeZero b] [NeZero c] in
private theorem move_reading {L : Face t a b → Tape N} {M : Face t b c → Tape N}
    {D : Face t c a → Tape N} {U : Set (Face t b c)} {V : Set (Face t c a)}
    (h : Reads L M D U V) (v : Point t a b c) :
    Reads (fun x => L (first v + x)) (fun y => M (mid v + y)) (fun z => D (last v + z))
      {y | mid v + y ∈ U} {z | last v + z ∈ V} := by
  intro x y z hy hz
  rw [h _ _ _ hy hz]
  simp [Triangle, first, mid, last]

private theorem partial_cover (F : Type u) [Field F] [Infinite F]
    {L : Face t a b → Tape N} {M : Face t b c → Tape N} {D : Face t c a → Tape N}
    {U : Set (Face t b c)} {V : Set (Face t c a)} (h : Reads L M D U V)
    (S : Set (Face t b c)) (T : Set (Face t c a)) (r : ℕ)
    (hr : (rectangle S T).card * gaps U V ^ r < Fintype.card (Point t a b c) ^ r) :
    Partial F S T (cost N r) := by
  classical
  induction r generalizing S T with
  | zero =>
    simp only [cost, pow_zero, mul_one, Nat.sub_self, zero_mul] at hr ⊢
    refine ⟨Fin.elim0, fun x y z => ?_⟩
    rw [Fintype.sum_empty, ite_eq_right]
    rintro ⟨hy, hz, he⟩
    have hempty : rectangle S T = ∅ := card_eq_zero.mp (by omega)
    have mem : (y.1, z.2.2, y.2) ∈ rectangle S T := by
      rw [rectangle, mem_filter]
      refine ⟨mem_univ _, hy, ?_⟩
      simpa only [last, he.2.1, he.2.2.2.1] using hz
    simp [hempty] at mem
  | succ r ih =>
    let bad := univ.filter (fun p : Point t a b c => mid p ∉ U ∨ last p ∉ V)
    obtain ⟨v, hv⟩ := small_shift (rectangle S T) bad r hr
    let A : Set (Face t b c) := {y | mid v + y ∈ U}
    let B : Set (Face t c a) := {z | last v + z ∈ V}
    have sub (S' : Set (Face t b c)) (T' : Set (Face t c a))
        (hs : ∀ y ∈ S', ∀ z ∈ T', y ∈ S ∧ z ∈ T ∧ (y ∉ A ∨ z ∉ B)) :
        Partial F S' T' (cost N r) := by
      apply ih
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card ?_)) hv
      intro p hp
      obtain ⟨_, hy, hz⟩ := mem_filter.mp hp
      obtain ⟨e, d, w⟩ := hs _ hy _ hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, e, d⟩, mem_filter.mpr ⟨mem_univ _, w⟩⟩
    have eq : cost N (r + 1) = (7 * N + 1) * 7 ^ N + (cost N r + cost N r) := by
      unfold cost
      rw [pow_succ, show 2 ^ r * 2 - 1 = 1 + ((2 ^ r - 1) + (2 ^ r - 1)) by
        have : 0 < 2 ^ r := by positivity
        omega]
      ring
    rw [eq]
    refine Partial.merge (partial_of_reading F (L := fun x => L (first v + x))
      (M := fun y => M (mid v + y)) (D := fun z => D (last v + z)) ?_)
      (sub (S \ A) T fun _ hy _ hz => ⟨hy.1, hz, Or.inl hy.2⟩)
      (sub (S ∩ A) (T \ B) fun _ hy _ hz => ⟨hy.1, hz.1, Or.inr hz.2⟩)
    exact fun x y z hy hz => move_reading h v x y z hy.2 hz.2

end Filling

private theorem cover_products (F : Type u) [Field F] [Infinite F] {N t a b c r : ℕ}
    {L : Face t a b → Tape N} {M : Face t b c → Tape N} {D : Face t c a → Tape N}
    {U : Set (Face t b c)} {V : Set (Face t c a)} (h : Reads L M D U V)
    (hg : (t * a * b * c) * (gaps U V) ^ r < (t * a * b * c) ^ r)
    (ht : 0 < t) (hv : 2 ≤ a * b * c) : Rep F t a b c (cost N r) := by
  classical
  have : NeZero t := NeZero.of_pos ht
  have : NeZero a := ⟨fun e => by simp [e] at hv⟩
  have : NeZero b := ⟨fun e => by simp [e] at hv⟩
  have : NeZero c := ⟨fun e => by simp [e] at hv⟩
  obtain ⟨f, hf⟩ := partial_cover F h Set.univ Set.univ r (by
    simpa [rectangle, Point, mul_assoc] using hg)
  exact ⟨f, fun x y z => by simpa using hf x y z⟩

private theorem Rep.mul {F : Type u} [Field F] {t a b c R t' a' b' c' R' : ℕ}
    (h : Rep F t a b c R) (h' : Rep F t' a' b' c' R') :
    Rep F (t * t') (a * a') (b * b') (c * c') (R * R') := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  let p (r : Fin R × Fin R') : RankOneTrilinearTerm F (Face (t * t') (a * a') (b * b'))
      (Face (t * t') (b * b') (c * c')) (Face (t * t') (c * c') (a * a')) :=
    ⟨fun x => (f r.1).left (high x) * (g r.2).left (low x),
     fun y => (f r.1).middle (high y) * (g r.2).middle (low y),
     fun z => (f r.1).right (high z) * (g r.2).right (low z)⟩
  refine ⟨p ∘ finProdFinEquiv.symm, fun x y z => ?_⟩
  calc
    _ = (if Triangle (high x) (high y) (high z) then (1 : F) else 0) *
        (if Triangle (low x) (low y) (low z) then (1 : F) else 0) := by
      rw [ite_zero_mul_ite_zero, one_mul, if_congr (triangle_product x y z) rfl rfl]
    _ = ∑ r, (p r).eval x y z := by
      rw [hf, hg, Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp [p, RankOneTrilinearTerm.eval]
      ring
    _ = _ := (finProdFinEquiv.symm.sum_comp (fun i => (p i).eval x y z)).symm

private theorem Rep.cycle {F : Type u} [Field F] {t a b c R : ℕ}
    (h : Rep F t a b c R) : Rep F t b c a R := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => ⟨(f i).middle, (f i).right, (f i).left⟩, fun x y z => ?_⟩
  have htri : Triangle x y z ↔ Triangle z x y := by
    unfold Triangle
    constructor
    · rintro ⟨e, d, p, q, r⟩
      exact ⟨(e.trans d).symm, e, r, p, q⟩
    · rintro ⟨e, d, p, q, r⟩
      exact ⟨d, (e.trans d).symm, q, r, p⟩
  rw [if_congr htri rfl rfl, hf]
  refine sum_congr rfl fun i _ => ?_
  dsimp [RankOneTrilinearTerm.eval]
  ring

private theorem cyclic_batch {F : Type u} [Field F] {t a b c R : ℕ} (ht : 0 < t)
    (h : Rep F t a b c R) (hR : ((R : ℝ) ^ 3 + (t : ℝ) ^ 3) <
      (t : ℝ) ^ 3 * ((a * b * c : ℕ) : ℝ) ^ Target) :
    ∃ s : ℕ, (s : ℝ) < ((a * b * c : ℕ) : ℝ) ^ Target ∧
      Batch F (a * b * c) (a * b * c) (a * b * c) (t ^ 3) s := by
  classical
  have cube := (h.mul h.cycle).mul h.cycle.cycle
  rw [show b * c * a = a * b * c by ring, show c * a * b = a * b * c by ring,
    show t * t * t = t ^ 3 by ring, show R * R * R = R ^ 3 by ring] at cube
  let s := R ^ 3 / t ^ 3 + 1
  have ht3 : 0 < t ^ 3 := by positivity
  have hpad : R ^ 3 ≤ s * t ^ 3 := by
    unfold s
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add ht3).le
  refine ⟨s, ?_, ?_⟩
  · have div := Nat.div_mul_le_self (R ^ 3) (t ^ 3)
    have le : s * t ^ 3 ≤ R ^ 3 + t ^ 3 := by
      unfold s
      rw [add_mul, one_mul]
      exact Nat.add_le_add_right div _
    have le' : (s : ℝ) * (t : ℝ) ^ 3 ≤ (R : ℝ) ^ 3 + (t : ℝ) ^ 3 := by exact_mod_cast le
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (t : ℝ) ^ 3 by positivity)
    rw [mul_comm _ (s : ℝ)]
    exact le'.trans_lt hR
  obtain ⟨f, hf⟩ := cube
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (R ^ 3)) ≤ Fintype.card (Fin s × Fin (t ^ 3)) by simpa using hpad)
  let A := Face (t ^ 3) (a * b * c) (a * b * c)
  let zero : RankOneTrilinearTerm F A A A := ⟨0, 0, 0⟩
  refine ⟨Function.extend e f (fun _ => zero), fun i j k x y z => ?_⟩
  have eq : (if i = j ∧ j = k then matrixMultiplicationTensor F (a * b * c) (a * b * c)
      (a * b * c) x y z else 0) =
      if Triangle (i, x) (j, y) (k, z) then (1 : F) else 0 := by
    unfold matrixMultiplicationTensor
    rw [← ite_and]
    exact if_congr (by unfold Triangle; exact and_assoc) rfl rfl
  rw [eq, hf]
  apply Fintype.sum_of_injective e e.injective
  · intro r hr
    rw [Function.extend_apply' _ _ _ hr]
    simp [zero, RankOneTrilinearTerm.eval]
  · intro r
    rw [e.injective.extend_apply]

private theorem admissible_of_batch {F : Type u} [Field F] {b t s : ℕ}
    (hb : 2 ≤ b) (ht : 0 < t) (hs : (s : ℝ) < (b : ℝ) ^ Target)
    (h : Batch F b b b t s) : HasRectangularCircuitExponent F 1 Target := by
  have hw : 0 ≤ Target := by norm_num [Target]
  refine ⟨zero_le_one, hw, ?_⟩
  intro ε hε
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hδ : 0 < ε / 2 := by positivity
  have growth := Real.one_lt_rpow hb' hδ
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (t : ℝ) growth
  have hdp : d ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hd
    exact (not_lt_of_ge (show (1 : ℝ) ≤ t by exact_mod_cast ht)) hd
  have hbase := hb.trans (Nat.le_self_pow hdp b)
  obtain ⟨f, hf⟩ := h.iterate ht d
  let g := fun r : Fin (s ^ d * t) => f (finProdFinEquiv.symm r)
  have hg : ∀ x y z, matrixMultiplicationTensor F (b ^ d) (b ^ d) (b ^ d) x y z =
      ∑ r, (g r).eval x y z := by
    intro x y z
    rw [hf]
    exact (finProdFinEquiv.symm.sum_comp (fun i => (f i).eval x y z)).symm
  have rank := decomposition_output_lower g hg ⟨0, by omega⟩
  have budget : ((s ^ d * t : ℕ) : ℝ) ≤ ((b ^ d : ℕ) : ℝ) ^ (Target + ε / 2) := by
    push_cast
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs.le d) hd.le
      (by positivity) (by positivity)).trans ?_
    have hpos : (0 : ℝ) < b := by linarith
    rw [← mul_pow, ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le,
      mul_comm, Real.rpow_natCast_mul hpos.le]
  obtain ⟨C, hC, hbound⟩ := bound_from_decomposition (b ^ d) (b ^ d) (s ^ d * t) 1
    (Target + ε / 2) (ε / 2) zero_le_one (by positivity) hδ hbase rank rank
    (by rw [Real.rpow_one]) budget g hg
  rw [show Target + ε / 2 + ε / 2 = Target + ε by ring] at hbound
  exact ⟨C, hC, 1, le_rfl, hbound⟩

private theorem efficient_of_network (D : Network) : Scheme := by
  obtain ⟨n, d, t, r, ht, hv, S, hg, hr⟩ := D.efficient_stream
  let N := D.length n d
  refine ⟨N, t, D.A n ^ d, D.B n ^ d, D.C n ^ d, r, ht, hv,
    (fun x => Network.flatten (D := D) (s := .x) (S.x x)),
    (fun y => Network.flatten (D := D) (s := .y) (S.y y)),
    (fun z => Network.flatten (D := D) (s := .z) (S.z z)), S.u, S.v, ?_, hg, ?_⟩
  · intro x y z hy hz
    exact (Network.flat_relation (D := D) (S.x x) (S.y y) (S.z z)).trans
      (S.certificate x y z hy hz)
  · have le : cost N r ≤ 2 ^ r * ((7 * N + 1) * 7 ^ N) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact lt_of_le_of_lt (add_le_add_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr le) 3) _) hr

private theorem efficient : Scheme := by
  have build (rs : List Row) (h : Verified rs) : Scheme := by
    cases rs with
    | nil => have := h.root; contradiction
    | cons r rs => exact efficient_of_network ⟨r, rs, h⟩
  obtain ⟨rs, h⟩ := checked_table
  exact build rs h

private theorem admissible (F : Type u) [Field F] [Infinite F] :
    HasRectangularCircuitExponent F 1 Target := by
  obtain ⟨N, t, a, b, c, r, ht, hv, L, M, D, U, V, h, hg, hR⟩ := efficient
  obtain ⟨s, hs, hs'⟩ := cyclic_batch ht (cover_products F h hg ht hv) hR
  exact admissible_of_batch hv (by positivity) hs hs'

end CyclicProducts.Internal

namespace SquareMatrixMultiplicationBoundsWanted

/-- **Duan–Wu–Zhou bound on the square exponent.** For every field $F$, the square matrix
multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.371866$.

Source: C15a [DWZ2022], Duan--Wu--Zhou bound `2.371866`. -/
public theorem duanWuZhou2022Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((2371866 : ℝ) / 1000000) := by
  intro F _
  apply rectangularCircuitExponent_le_of_admissible
  exact circuit_admissible_of_common_field F
    (CyclicProducts.Internal.admissible (AlgebraicClosure F))

end SquareMatrixMultiplicationBoundsWanted
end
end Cslib.Complexity.Algebraic
