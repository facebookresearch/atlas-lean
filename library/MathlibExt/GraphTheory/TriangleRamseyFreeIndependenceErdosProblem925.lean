/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Independent sets in graphs that are not Ramsey for the triangle (Erdős Problem 925)

Erdős Problem 925: is there a constant `δ > 0` such that, for all large `n`, if `G` is a graph on
`n` vertices which is not Ramsey for `K₃` (there exists a `2`-colouring of the edges of `G` with no
monochromatic triangle) then `G` contains an independent set of size `≫ n^{1/3 + δ}`?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GraphTheory.TriangleRamseyFreeIndependenceErdosProblem925Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #925, https://www.erdosproblems.com/925 (status
DISPROVED). UnsolvedMath record UM-30007092 (`EP-925`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A `2`-colouring of the edges with no monochromatic triangle amounts to writing `G = G₁ ⊔ G₂` with
`G₁` and `G₂` triangle-free (`CliqueFree 3`). `≫ n^{1/3 + δ}` means at least `c n^{1/3 + δ}` for a
constant `c > 0`; the claim is that some `δ` and `c` work for all large `n`. formal-conjectures has
no statement of this problem.
-/

/-- Erdős Problem 925: there are `δ > 0` and `c > 0` such that for all large `n`, every graph on `n`
vertices whose edges can be coloured with two colours without a monochromatic triangle (that is,
which is the union of two triangle-free graphs) has an independent set of size at least
`c n^{1/3 + δ}`. -/
def nonRamseyTriangleLargeIndependentSet : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (∃ G₁ G₂ : SimpleGraph (Fin n), G₁.CliqueFree 3 ∧ G₂.CliqueFree 3 ∧ G = G₁ ⊔ G₂) →
      ∃ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) ∧
        c * (n : ℝ) ^ ((1 : ℝ) / 3 + δ) ≤ s.card

open Finset Filter Real
open scoped Topology

/-!
The proof below gives the bound `112 q k²` on `q³` vertices for `q = 2^k`, `k ≥ 1`.
It suffices for the refutation. We derive this bound here, not the sharper logarithmic
factor mentioned in the statement's original credit.

Source: [N. Alon and V. Rödl, *Sharp bounds for some multicolor Ramsey numbers*
(§1, (1) with `k = 2`)][alon2005sharp] (not read; unverified).

* In characteristic two, join points of `K³` differing by `a (1, t, t²)` if `χ(a t³) = -1`.
  The conic forces the three steps of a triangle onto one line, where the signs rule it out.
* `spectrum` is the character transform of twice the adjacency kernel. The negative part comes
  from roots of a monic cubic. Orthogonality then forces a vertex of high degree in any set of
  more than `6q²` points.
* Branching on such vertices gives a small family of sets of size at most `6q²` containing
  every independent set. Choose two maps into `K³` together by averaging an exponential moment.
  The preimages of any two covering sets meet in at most `112 q k²` indices. This bounds every
  common independent set of the two pullback graphs.
-/

section Conic

variable {K : Type} [Field K]

private abbrev Point (K : Type) := K × K × K

private def step (t a : K) : Point K := (a, a * t, a * t ^ 2)

private def pairing (u x : Point K) : K := u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2

private lemma pairing_add (u x y : Point K) : pairing u (x + y) = pairing u x + pairing u y := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

variable (χ : AddChar K ℝ)

private def related (x y : Point K) : Prop :=
  ∃ t a : K, x + y = step t a ∧ χ (a * t ^ 3) = -1

private lemma nonzero_step {t a : K} (h : χ (a * t ^ 3) = -1) : a ≠ 0 := by
  rintro rfl
  norm_num [AddChar.map_zero_eq_one] at h

/-- Two nonzero steps whose sum is a step lie on the same line. -/
private lemma same_direction {t u v a b c : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : step t a + step u b = step v c) : t = u := by
  simp only [step, Prod.mk_add_mk, Prod.mk.injEq] at h
  have he : a * b * (t - u) ^ 2 = 0 := by
    calc
      _ = (a + b) * (a * t ^ 2 + b * u ^ 2) - (a * t + b * u) ^ 2 := by ring
      _ = 0 := by rw [h.1, h.2.1, h.2.2]; ring
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero ha hb)))

variable [CharP K 2]

private def conicGraph : SimpleGraph (Point K) where
  Adj := related χ
  symm := ⟨fun x y h ↦ by unfold related at *; rwa [add_comm]⟩
  loopless := by
    constructor
    rintro x ⟨t, a, he, ha⟩
    apply nonzero_step χ ha
    simpa [step, CharTwo.add_self_eq_zero] using (congrArg Prod.fst he).symm

private lemma no_triangle {x y z : Point K} (hxy : (conicGraph χ).Adj x y)
    (hyz : (conicGraph χ).Adj y z) (hxz : (conicGraph χ).Adj x z) : False := by
  obtain ⟨t, a, e₁, h₁⟩ := hxy
  obtain ⟨u, b, e₂, h₂⟩ := hyz
  obtain ⟨v, c, e₃, h₃⟩ := hxz
  have he : step t a + step u b = step v c := by
    rw [← e₁, ← e₂, ← e₃, ← add_assoc, add_assoc x y y]
    have hy : y + y = 0 := by ext <;> simp [CharTwo.add_self_eq_zero]
    rw [hy, add_zero]
  have htu := same_direction (nonzero_step χ h₁) (nonzero_step χ h₂) he
  subst u
  simp only [step, Prod.mk_add_mk, Prod.mk.injEq] at he
  have htv : t = v := mul_left_cancel₀ (nonzero_step χ h₃) (by
    rw [← he.1, add_mul]; exact he.2.1.trans (by rw [he.1]))
  subst v
  rw [← he.1, add_mul, AddChar.map_add_eq_mul, h₁, h₂] at h₃
  norm_num at h₃

variable [Fintype K]

omit [CharP K 2] in
open Classical in
/-- Orthogonality in three coordinates. -/
private lemma orthogonal (hχ : χ.IsPrimitive) (x : Point K) :
    ∑ u : Point K, χ (pairing u x) = if x = 0 then (Fintype.card K : ℝ) ^ 3 else 0 := by
  obtain ⟨a, b, c⟩ := x
  simp only [Point, Fintype.sum_prod_type, pairing, AddChar.map_add_eq_mul, ← mul_sum,
    ← sum_mul, AddChar.sum_mulShift _ hχ, Prod.mk_eq_zero]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha, hb, hc, pow_succ, mul_assoc]

omit [Fintype K] in
private lemma char_sq (a : K) : χ a ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

private noncomputable def spectrum (u : Point K) : ℝ :=
  ∑ p : K × K, (1 - χ (p.2 * p.1 ^ 3)) * χ (pairing u (step p.1 p.2))

private def quad (u : Point K) (t : K) := u.2.2 * t ^ 2 + u.2.1 * t + u.1

omit [CharP K 2] in
open Classical Polynomial in
private lemma cubic_bound (u : Point K) :
    #{t : K | quad u t + t ^ 3 = 0} ≤ 3 := by
  let p : K[X] := C 1 * X ^ 3 + C u.2.2 * X ^ 2 + C u.2.1 * X + C u.1
  have hd : p.natDegree = 3 := natDegree_cubic one_ne_zero
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  refine (card_le_degree_of_subset_roots (p := p) ?_).trans hd.le
  intro t ht
  rw [mem_roots hp, IsRoot.def]
  simpa [p, quad, add_comm, add_left_comm, add_assoc] using (mem_filter.mp ht).2

omit [CharP K 2] in
open Classical in
private lemma spectrum_lower (hχ : χ.IsPrimitive) (u : Point K) :
    (if u = 0 then (Fintype.card K : ℝ) ^ 2 else 0) - 3 * Fintype.card K ≤ spectrum χ u := by
  let q : ℝ := Fintype.card K
  have hex : spectrum χ u = (∑ t, if quad u t = 0 then q else 0) -
      ∑ t, if quad u t + t ^ 3 = 0 then q else 0 := by
    rw [spectrum, Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    have hp (a : K) : pairing u (step t a) = a * quad u t := by
      simp only [pairing, step, quad]; ring
    simp_rw [hp, sub_mul, one_mul, ← AddChar.map_add_eq_mul, ← mul_add, add_comm (t ^ 3),
      sum_sub_distrib, AddChar.sum_mulShift _ hχ]
    simp [q, apply_ite Nat.cast]
  rw [hex]
  apply sub_le_sub
  · split_ifs with h
    · subst u
      simp [quad, q, sq]
    · exact sum_nonneg fun _ _ ↦ by unfold q; split <;> positivity
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cubic_bound u) (by unfold q; positivity)

omit [Fintype K] in
private lemma double_zero (x y : Point K) : x + y = 0 ↔ x = y := by
  have hn : -y = y := by ext <;> simp [CharTwo.neg_eq]
  rw [← eq_neg_iff_add_eq_zero, hn]

omit [CharP K 2] [Fintype K] in
/-- A nonzero step uniquely specifies its parameters. -/
private lemma step_unique {p r : K × K} (hp : χ (p.2 * p.1 ^ 3) = -1)
    (h : step p.1 p.2 = step r.1 r.2) : p = r := by
  simp only [step, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ (nonzero_step χ hp) (h.2.1.trans (by rw [h.1]))) h.1

open Classical in
private lemma kernel_upper (hχ : χ.IsPrimitive) (x y : Point K) :
    ∑ u : Point K, spectrum χ u * χ (pairing u (x + y)) ≤
      if (conicGraph χ).Adj x y then 2 * (Fintype.card K : ℝ) ^ 3 else 0 := by
  simp only [spectrum, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← pairing_add]
  rw [sum_comm]
  simp only [← mul_sum, orthogonal χ hχ, double_zero]
  by_cases h : (conicGraph χ).Adj x y
  · rw [ite_eq_left h]
    obtain ⟨t, a, he, ha⟩ := h
    rw [sum_eq_single (t, a)]
    · simp only [he, ha, ite_true]; norm_num
    · intro p _ hp
      by_cases e : step p.1 p.2 = x + y
      · exact (hp (step_unique χ (p := (t, a)) ha (he.symm.trans e.symm)).symm).elim
      · simp [e]
    · simp
  · rw [ite_eq_right h]
    apply le_of_eq
    apply sum_eq_zero
    intro p _
    by_cases e : step p.1 p.2 = x + y
    · have ho := (sq_eq_one_iff.mp (char_sq χ (p.2 * p.1 ^ 3))).resolve_right
        (fun hm ↦ h ⟨p.1, p.2, e.symm, hm⟩)
      simp [ho]
    · simp [e]

omit [CharP K 2] in
private lemma energy_identity (S : Finset (Point K)) (w : Point K → ℝ) :
    ∑ u, w u * (∑ x ∈ S, χ (pairing u x)) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ u, w u * χ (pairing u (x + y)) := by
  simp only [sq, sum_mul, mul_sum, pairing_add, AddChar.map_add_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  simp only [mul_comm]

private lemma parseval (hχ : χ.IsPrimitive) (S : Finset (Point K)) :
    ∑ u, (∑ x ∈ S, χ (pairing u x)) ^ 2 = (S.card : ℝ) * (Fintype.card K : ℝ) ^ 3 := by
  classical
  have h := energy_identity χ S (fun _ ↦ 1)
  simp only [one_mul, orthogonal χ hχ, double_zero] at h
  rw [h]
  simp [sum_ite_eq, nsmul_eq_mul]

open Classical in
private lemma dense (hχ : χ.IsPrimitive) (S : Finset (Point K))
    (hS : 6 * (Fintype.card K) ^ 2 < S.card) :
    ∃ x ∈ S, S.card ≤ 4 * Fintype.card K * #{y ∈ S | (conicGraph χ).Adj x y} := by
  let q : ℝ := Fintype.card K
  let m : ℝ := S.card
  have hq : 0 < q := by unfold q; positivity
  have hm : 6 * q ^ 2 < m := by unfold q m; exact_mod_cast hS
  have hm' : 0 < m := lt_trans (by positivity) hm
  let f := fun u ↦ (∑ x ∈ S, χ (pairing u x)) ^ 2
  have low : q ^ 2 * m ^ 2 - 3 * q * (m * q ^ 3) ≤ ∑ u, spectrum χ u * f u := by
    have h := sum_le_sum (s := univ) fun u _ ↦
      mul_le_mul_of_nonneg_right (spectrum_lower χ hχ u) (show 0 ≤ f u from sq_nonneg _)
    have hf : ∑ u, f u = m * q ^ 3 := parseval χ hχ S
    have hz : f 0 = m ^ 2 := by simp [f, pairing, m, AddChar.map_zero_eq_one]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hf, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, hz] at h
    exact h
  rw [show (∑ u, spectrum χ u * f u) = _ from energy_identity χ S (spectrum χ)] at low
  by_contra! h
  have high : (∑ x ∈ S, ∑ y ∈ S, ∑ u, spectrum χ u * χ (pairing u (x + y))) ≤
      ∑ _x ∈ S, m * q ^ 2 / 2 := by
    refine sum_le_sum fun x hx ↦ (sum_le_sum fun y _ ↦ kernel_upper χ hχ x y).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hd : 4 * q * (#{y ∈ S | (conicGraph χ).Adj x y} : ℝ) < m := by
      unfold m q; exact_mod_cast h x hx
    change _ * (2 * q ^ 3) ≤ _
    linarith only [mul_lt_mul_of_pos_right hd (sq_pos_of_pos hq)]
  rw [sum_const, nsmul_eq_mul] at high
  change _ ≤ m * _ at high
  linarith only [low.trans high, mul_lt_mul_of_pos_right hm (show 0 < m * q ^ 2 by positivity)]

end Conic

section Containers

variable {V : Type} [Fintype V]

/-- Branch on a vertex of high degree. Keeping the vertex removes its neighbours, so
only `r` such branches are needed along a path. The other branch just skips the vertex. -/
private lemma cover (G : SimpleGraph V) [DecidableRel G.Adj] (B D : ℕ) (hD : 0 < D)
    (hd : ∀ S : Finset V, B < S.card → ∃ x ∈ S, S.card ≤ D * #{y ∈ S | G.Adj x y})
    (S : Finset V) (r : ℕ) (hS : (S.card : ℝ) ≤ B * (1 + 1 / (D : ℝ)) ^ r) :
    ∃ C : Finset (Finset V), C.card ≤ (S.card + 1) * (Fintype.card V + 1) ^ r ∧
      (∀ A ∈ C, A.card ≤ B) ∧
      ∀ I : Finset V, I ⊆ S → G.IsIndepSet I → ∃ A ∈ C, I ⊆ A := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : S.card ≤ B
    · refine ⟨{S}, ?_, by simpa using h, fun I hI _ ↦ ⟨S, mem_singleton_self S, hI⟩⟩
      rw [card_singleton]
      exact Nat.succ_le_of_lt (by positivity)
    obtain ⟨x, hx, hdeg⟩ := hd S (lt_of_not_ge h)
    cases r with
    | zero => simp at hS; contradiction
    | succ r =>
      let T := S.filter fun y ↦ ¬ G.Adj x y
      have hc : #{y ∈ S | G.Adj x y} + T.card = S.card :=
        card_filter_add_card_filter_not (s := S) (G.Adj x)
      have ht : T ⊂ S := by
        refine ⟨filter_subset _ _, fun he ↦ ?_⟩
        have := card_le_card he
        have hz : #{y ∈ S | G.Adj x y} = 0 := by omega
        rw [hz, mul_zero] at hdeg
        omega
      have hT : (T.card : ℝ) ≤ B * (1 + 1 / (D : ℝ)) ^ r := by
        have hpos : 0 < (D : ℝ) := by exact_mod_cast hD
        have hn : (T.card : ℝ) / D ≤ (#{y ∈ S | G.Adj x y} : ℝ) := by
          rw [div_le_iff₀ hpos, mul_comm]
          exact_mod_cast (card_le_card ht.1).trans hdeg
        apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 1 + 1 / D by positivity)
        rw [mul_assoc, ← pow_succ]
        apply le_trans _ hS
        rw [mul_add, mul_one, ← mul_div_assoc, mul_one, ← hc, Nat.cast_add, add_comm]
        exact add_le_add_left hn _
      obtain ⟨C, hc₁, hc₂, hc₃⟩ := ih T ht r hT
      obtain ⟨E, he₁, he₂, he₃⟩ := ih (S.erase x) (erase_ssubset hx) (r + 1)
        ((Nat.cast_le.mpr (card_le_card (erase_subset x S))).trans hS)
      refine ⟨C ∪ E, ?_, ?_, ?_⟩
      · refine (card_union_le C E).trans ((Nat.add_le_add hc₁ he₁).trans ?_)
        rw [card_erase_add_one hx]
        have hC := Nat.mul_le_mul_right ((Fintype.card V + 1) ^ r)
          (Nat.add_le_add_right (card_le_univ T) 1)
        rw [← pow_succ'] at hC
        rw [add_mul S.card 1, one_mul, add_comm (S.card * _)]
        exact Nat.add_le_add_right hC _
      · intro A hA
        exact (mem_union.mp hA).elim (hc₂ A) (he₂ A)
      · intro I hI hi
        by_cases hxi : x ∈ I
        · have hsub : I ⊆ T := by
            intro y hy
            exact mem_filter.mpr ⟨hI hy, fun e ↦ hi hxi hy e.ne e⟩
          obtain ⟨A, ha, hs⟩ := hc₃ I hsub hi
          exact ⟨A, mem_union_left _ ha, hs⟩
        · obtain ⟨A, ha, hs⟩ := he₃ I (subset_erase.mpr ⟨hI, hxi⟩) hi
          exact ⟨A, mem_union_right _ ha, hs⟩

variable [DecidableEq V]

/-- Exponential moment of the number of hits in `A`, summed over all maps. -/
private lemma moment (A : Finset V) (n : ℕ) (d : ℝ)
    (h : (n : ℝ) * (2 * A.card) ≤ d * Fintype.card V) [Nonempty V] :
    ∑ f : Fin n → V, exp (#{i | f i ∈ A} : ℝ) ≤
      (Fintype.card V : ℝ) ^ n * exp d := by
  let w := fun v : V ↦ if v ∈ A then exp 1 else 1
  have prod (f : Fin n → V) : exp (#{i | f i ∈ A} : ℝ) = ∏ i, w (f i) := by
    simp only [w, ← prod_filter, prod_const, exp_one_pow]
  have sumw : ∑ v, w v = Fintype.card V + (A.card : ℝ) * (exp 1 - 1) := by
    have he (v : V) : w v = 1 + if v ∈ A then exp 1 - 1 else 0 := by
      unfold w; split <;> ring
    simp only [he, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, card_univ, nsmul_eq_mul, mul_one]
  simp_rw [prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : V) ↦ w v), prod_const, card_univ,
    Fintype.card_fin, sumw]
  let N : ℝ := Fintype.card V
  have hp : 0 < N := by unfold N; positivity
  have hl : N + A.card * (exp 1 - 1) ≤ N * exp (2 * A.card / N) := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * A.card / N)) hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at hm
    linarith only [hm,
      mul_le_mul_of_nonneg_left exp_one_lt_three.le (Nat.cast_nonneg (α := ℝ) A.card)]
  have hw : 0 ≤ N + A.card * (exp 1 - 1) := by
    have : 0 ≤ exp 1 - 1 := by linarith [exp_one_gt_two]
    positivity
  refine (pow_le_pow_left₀ hw hl n).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  exact h

/-- Let `C` be a family of at most `exp b` subsets of a nonempty finite set `V`.
If `2 n |A| ≤ d |V|` for every `A ∈ C`, there is a map `Fin n → V` for which each
`A ∈ C` contains the images of at most `b + d` indices. -/
private lemma sample [Nonempty V] (C : Finset (Finset V)) (n : ℕ) (b d : ℝ)
    (hb : (C.card : ℝ) ≤ exp b)
    (hd : ∀ A ∈ C, (n : ℝ) * (2 * A.card) ≤ d * Fintype.card V) :
    ∃ f : Fin n → V, ∀ A ∈ C, (#{i | f i ∈ A} : ℝ) ≤ b + d := by
  have h : (∑ f : Fin n → V, ∑ A ∈ C, exp (#{i | f i ∈ A} : ℝ)) ≤
      ∑ _f : Fin n → V, exp (b + d) := by
    rw [sum_comm]
    refine (sum_le_sum fun A hA ↦ moment A n d (hd A hA)).trans ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, exp_add]
    calc
      _ ≤ exp b * ((Fintype.card V : ℝ) ^ n * exp d) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨f, fun A hA ↦ exp_le_exp.mp ?_⟩
  exact (single_le_sum (f := fun B : Finset V ↦ exp (#{i | f i ∈ B} : ℝ))
    (fun _ _ ↦ (exp_pos _).le) hA).trans hf

end Containers

private lemma boxes_bound (k q : ℕ) (hk : 1 ≤ k) (hq : q = 2 ^ k) :
    (((q : ℝ) ^ 3 + 1) ^ (4 * q * k + 1)) ^ 2 ≤ exp (40 * q * (k : ℝ) ^ 2) := by
  have hqr : (q : ℝ) = 2 ^ k := by exact_mod_cast hq
  have hq₁ : (2 : ℝ) ≤ q := hqr.ge.trans' (le_self_pow₀ (by norm_num) (by omega))
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : (q : ℝ) ^ 3 + 1 ≤ exp (4 * k) := by
    calc
      _ ≤ (q : ℝ) ^ 4 := by
        have h3 := one_le_pow₀ (show (1 : ℝ) ≤ q by linarith) (n := 3)
        nlinarith only [h3,
          mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ (q : ℝ) ^ 3 by positivity)]
      _ ≤ exp (k : ℝ) ^ 4 := by
        rw [hqr, ← exp_one_pow]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _) _
      _ = _ := by rw [← exp_nat_mul]; norm_num
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase _) 2).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
  push_cast
  have hqk : 1 ≤ (q : ℝ) * k := one_le_mul_of_one_le_of_one_le (by linarith) hk₁
  linarith only [mul_le_mul_of_nonneg_right hqk (Nat.cast_nonneg (α := ℝ) k)]

private lemma indep_image {V : Type} [DecidableEq V] {n : ℕ} (G : SimpleGraph V) (f : Fin n → V)
    (H : SimpleGraph (Fin n)) (hle : G.comap f ≤ H) (s : Finset (Fin n)) (hs : H.IsIndepSet s) :
    G.IsIndepSet (s.image f) := by
  intro x hx y hy hne e
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact hs ha hb (ne_of_apply_ne f hne) (hle e)

/-- For `k ≥ 1` and `q = 2^k`, there are two triangle-free graphs on `q³` vertices
whose common independent sets all have size at most `112 q k²`. -/
private lemma construction (q k : ℕ) (hk : 1 ≤ k) (hq : q = 2 ^ k) :
    ∃ G H : SimpleGraph (Fin (q ^ 3)), G.CliqueFree 3 ∧ H.CliqueFree 3 ∧
      ∀ s : Finset (Fin (q ^ 3)), (G ⊔ H).IsIndepSet s → (s.card : ℝ) ≤ 112 * q * (k : ℝ) ^ 2 := by
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, hq]; exact GaloisField.card 2 k (by omega)
  let V := Point K
  have hV : Fintype.card V = q ^ 3 := by simp [V, Point, hK]; ring
  have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let χ := AddChar.traceChar K hζ
  let G := conicGraph χ
  have hp : 0 < q := by rw [hq]; positivity
  have hd : ∀ S : Finset V, 6 * q ^ 2 < S.card →
      ∃ x ∈ S, S.card ≤ 4 * q * #{y ∈ S | G.Adj x y} := by
    rw [← hK]
    exact dense χ (AddChar.isPrimitive_traceChar hζ)
  have hinit : ((univ : Finset V).card : ℝ) ≤
      (↑(6 * q ^ 2 : ℕ) : ℝ) * (1 + 1 / (↑(4 * q : ℕ) : ℝ)) ^ (4 * q * k) := by
    let D := 4 * q
    have hD : 0 < (D : ℝ) := by unfold D; positivity
    have h2 : 2 ≤ (1 + 1 / (D : ℝ)) ^ D := by
      have h := one_add_mul_le_pow (a := 1 / (D : ℝ)) (by linarith [one_div_pos.mpr hD]) D
      rw [mul_one_div_cancel hD.ne'] at h
      norm_num at h ⊢
      exact h
    rw [card_univ, hV, pow_mul]
    have hq' : (q : ℝ) ≤ ((1 + 1 / (D : ℝ)) ^ D) ^ k := by
      have : (q : ℝ) = 2 ^ k := by exact_mod_cast hq
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 k)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq' (by positivity))
    push_cast
    nlinarith [show 0 ≤ (q : ℝ) ^ 3 by positivity]
  obtain ⟨C, hc, hsmall, hcover⟩ := cover G (6 * q ^ 2) (4 * q) (by positivity) hd univ
    (4 * q * k) hinit
  let boxes := (C ×ˢ C).image fun p ↦ p.1 ×ˢ p.2
  have hb : (boxes.card : ℝ) ≤ exp (40 * q * (k : ℝ) ^ 2) := by
    rw [card_univ, hV, ← pow_succ'] at hc
    have hb' : boxes.card ≤ ((q ^ 3 + 1) ^ (4 * q * k + 1)) ^ 2 := by
      refine card_image_le.trans ?_
      rw [card_product, sq]
      exact Nat.mul_le_mul hc hc
    exact le_trans (by exact_mod_cast hb') (boxes_bound k q hk hq)
  have hbox : ∀ A ∈ boxes, (↑(q ^ 3 : ℕ) : ℝ) * (2 * A.card) ≤
      72 * q * Fintype.card (V × V) := by
    intro A ha
    obtain ⟨⟨X, Y⟩, hxy, rfl⟩ := mem_image.mp ha
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    rw [card_product, Fintype.card_prod, hV]
    have hxy' := Nat.mul_le_mul (hsmall X hx) (hsmall Y hy)
    have hle := Nat.mul_le_mul_left (q ^ 3) (Nat.mul_le_mul_left 2 hxy')
    exact_mod_cast hle.trans (le_of_eq (show q ^ 3 * (2 * (6 * q ^ 2 * (6 * q ^ 2))) =
      72 * q * (q ^ 3 * q ^ 3) by ring))
  obtain ⟨f, hf⟩ := sample boxes (q ^ 3) _ (72 * q) hb hbox
  let g := fun i ↦ (f i).1
  let h := fun i ↦ (f i).2
  have hfree (a : Fin (q ^ 3) → V) : (G.comap a).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact no_triangle χ (x := a x) (y := a y) (z := a z) hxy hyz hxz
  refine ⟨G.comap g, G.comap h, hfree g, hfree h, ?_⟩
  intro s hs
  obtain ⟨X, hx, hx'⟩ := hcover _ (subset_univ _) (indep_image G g _ le_sup_left s hs)
  obtain ⟨Y, hy, hy'⟩ := hcover _ (subset_univ _) (indep_image G h _ le_sup_right s hs)
  have hs' : s ⊆ univ.filter fun i ↦ f i ∈ X ×ˢ Y := fun i hi ↦
    mem_filter.mpr ⟨mem_univ _, mem_product.mpr
      ⟨hx' (mem_image_of_mem g hi), hy' (mem_image_of_mem h hi)⟩⟩
  have he := hf (X ×ˢ Y) (mem_image.mpr ⟨(X, Y), mk_mem_product hx hy, rfl⟩)
  refine (Nat.cast_le.mpr (card_le_card hs')).trans (he.trans ?_)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hk' (n := 2)) (Nat.cast_nonneg (α := ℝ) q)]

private lemma growth (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 112 * (2 : ℝ) ^ k * (k : ℝ) ^ 2 <
      c * ((2 : ℝ) ^ k) ^ (1 + 3 * δ) := by
  let r : ℝ := (2 : ℝ) ^ (3 * δ)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < c / 112 by positivity))] with k hk
  have h' := (div_lt_div_iff₀ (show 0 < r ^ k from pow_pos (by linarith) k)
    (by norm_num : (0 : ℝ) < 112)).mp hk
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num)]
  change _ < c * (2 ^ k * r ^ k)
  linarith only [mul_lt_mul_of_pos_right h' (show 0 < (2 : ℝ) ^ k by positivity)]

/--
Resolved false: the question asks whether `R(3, 3, m) ≪ m^{3 - c}` for some `c > 0`
(erdosproblems.com/925), and Alon and Rödl proved `R(3, 3, m) ≥ m³ / (log m)^{4 + o(1)}`: there are
graphs on `m^{3 - o(1)}` vertices, each the union of two triangle-free graphs, with no independent
set of size `m`, so no `δ > 0` and `c > 0` work. Source: T. F. Bloom, Erdős Problems, Problem #925,
https://www.erdosproblems.com/925 (status DISPROVED); resolution: N. Alon and V. Rödl, Sharp bounds
for some multicolor Ramsey numbers, Combinatorica (2005), 125-141, Section 1, (1) with k = 2: r(K₃,
K₃, K_m) = Θ(m³ polylog m); erdosproblems.com/925: the question asks whether R(3, 3, m) ≪ m^{3-c}
for some c > 0, disproved by the bound m³/(log m)^{4+o(1)} ≪ R(3, 3, m),
http://tau.ac.il/~nogaa/PDFS/arodl4.pdf.
-/
public theorem nonRamseyTriangleLargeIndependentSet_refuted :
    ¬ nonRamseyTriangleLargeIndependentSet := by
  rintro ⟨δ, hδ, c, hc, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨k, hg, hk, hkN⟩ := ((growth δ c hδ hc).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop N))).exists
  have hn : N ≤ (2 ^ k) ^ 3 := hkN.trans ((Nat.lt_two_pow_self).le.trans
    (le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) (by decide : (3 : ℕ) ≠ 0)))
  obtain ⟨G, H, hG, hH, hi⟩ := construction (2 ^ k) k hk rfl
  obtain ⟨s, hs, hl⟩ := hN _ hn (G ⊔ H) ⟨G, H, hG, hH, rfl⟩
  have hu := hl.trans (hi s hs)
  push_cast at hu
  rw [← Real.rpow_natCast_mul (by positivity),
    show (↑(3 : ℕ) : ℝ) * (1 / 3 + δ) = 1 + 3 * δ by ring] at hu
  exact hg.not_ge hu

end MathlibExt.GraphTheory.TriangleRamseyFreeIndependenceErdosProblem925Wanted
