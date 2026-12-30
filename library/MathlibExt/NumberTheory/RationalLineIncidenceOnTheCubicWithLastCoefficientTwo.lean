/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Geometric lines through rational points of a diagonal cubic
-/

namespace DiagonalLineIncidence
open Finset
private abbrev V (K : Type*) :=
  K × K × K × K

private def cubic {K : Type*} [CommRing K] (v : V K) :=
  v.1 ^ 3 + v.2.1 ^ 3 + v.2.2.1 ^ 3 + 2 * v.2.2.2 ^ 3

private def chart {K : Type*} [Zero K] [One K] (v : V K) : Prop :=
  v.1 = 1 ∨ v.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 0 ∧ (v.2.2.1 = 1 ∨ v.2.2.1 = 0 ∧ v.2.2.2 = 1))

private def perm {K : Type*} (i : Fin 3) (v : V K) : V K :=
  if i = 0 then v
  else if i = 1 then (v.1, v.2.2.1, v.2.1, v.2.2.2) else (v.2.1, v.2.2.1, v.1, v.2.2.2)

private abbrev slope (K : Type*) [Field K] (c : K) :=
  { u : K // u ^ 3 = c }

private abbrev Line (K : Type*) [Field K] :=
  Fin 3 × slope K 1 × slope K 2

private def through {K : Type*} [Field K] (l : Line K) (v : V K) : Prop :=
  let (a, b, c, d) := perm l.1 v
  a + l.2.1.val * b = 0 ∧ c + l.2.2.val * d = 0

private lemma onCubic {K : Type*} [Field K] (l : Line K) (v : V K) (e : through l v) :
    cubic v = 0 := by
  obtain ⟨i, ⟨r, hr⟩, ⟨s, hs⟩⟩ := l; obtain ⟨a, b, c, d⟩ := v
  fin_cases i
  · change a+r*b=0 ∧ c+s*d=0 at e
    change a^3+b^3+c^3+2*d^3=0
    rw [eq_neg_of_add_eq_zero_left e.1,eq_neg_of_add_eq_zero_left e.2]
    linear_combination -b^3*hr-d^3*hs
  · change a+r*c=0 ∧ b+s*d=0 at e
    change a^3+b^3+c^3+2*d^3=0
    rw [eq_neg_of_add_eq_zero_left e.1,eq_neg_of_add_eq_zero_left e.2]
    linear_combination -c^3*hr-d^3*hs
  · change b+r*c=0 ∧ a+s*d=0 at e
    change a^3+b^3+c^3+2*d^3=0
    rw [eq_neg_of_add_eq_zero_left e.1,eq_neg_of_add_eq_zero_left e.2]
    linear_combination -c^3*hr-d^3*hs

private def leftPt {K : Type*} [Field K] (i : Fin 3) (r : K) : V K :=
  ![(-r, 1, 0, 0), (-r, 0, 1, 0), (0, -r, 1, 0)] i

private def rightPt {K : Type*} [Field K] (i : Fin 3) (r : K) : V K :=
  ![(0, 0, -r, 1), (0, -r, 0, 1), (-r, 0, 0, 1)] i

private lemma distinct {K : Type*} [Field K] :
    Function.Injective (fun l : Line K => through l) := by
  rintro ⟨i, r, s⟩ ⟨j, r', s'⟩ eq
  have non : r.val ≠ 0 := by intro h; have e := r.property; rw [h] at e; simp at e
  have p : through (i, r, s) (leftPt i r.val) := by
    fin_cases i <;> simp [leftPt, through, perm]
  have q : through (i, r, s) (rightPt i s.val) := by
    fin_cases i <;> simp [rightPt, through, perm]
  have pp : through (j, r', s') (leftPt i r.val) := (congrFun eq (leftPt i r.val)).mp p
  have qq : through (j, r', s') (rightPt i s.val) := (congrFun eq (rightPt i s.val)).mp q
  have ij : i = j := by
    by_contra h
    fin_cases i <;> fin_cases j <;> simp_all [through, perm, leftPt]
  subst j
  have hr : r = r' := by
    apply Subtype.ext
    fin_cases i <;> simp [through, perm, leftPt] at pp <;> linear_combination -pp
  have hs : s = s' := by
    apply Subtype.ext
    fin_cases i <;> simp [through, perm, rightPt] at qq <;> linear_combination -qq
  rw [hr, hs]

private def weight {K : Type*} [Field K] [DecidableEq K] (c a b : K) : ℕ :=
  if a ^ 3 + c * b ^ 3 = 0 then if b = 0 then 3 else 1 else 0

private lemma weightCard {K : Type*} [Field K] [DecidableEq K] (c a b : K)
    (h : Nat.card (slope K c) = 3) :
    Nat.card { r : slope K c // a + r.val * b = 0 } = weight c a b := by
  classical
  have solve (r : slope K c) (z : a + r.val * b = 0) : a ^ 3 + c * b ^ 3 = 0 := by
    rw [eq_neg_of_add_eq_zero_left z]; linear_combination -b ^ 3 * r.property
  unfold weight; split_ifs with e z
  · subst b; simp only [mul_zero, add_zero] at e ⊢; have az : a = 0 := by simpa using e
    subst a; exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))).trans h
  · let r : K := -a / b
    have hr : r ^ 3 = c := by
      dsimp [r]; rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 3 z)).mpr; linear_combination -e
    let pt : { u : slope K c // a + u.val * b = 0 } :=
      ⟨⟨r, hr⟩, by dsimp [r]; field_simp; ring⟩
    apply Nat.card_eq_one_iff_unique.mpr; refine ⟨⟨?_⟩, ⟨pt⟩⟩; intro y v
    apply Subtype.ext; apply Subtype.ext; apply mul_right_cancel₀ z
    linear_combination y.property - v.property
  · have no : IsEmpty { r : slope K c // a + r.val * b = 0 } :=
      ⟨fun u => e (solve _ u.property)⟩
    simp

private def hit {K : Type*} [Field K] [DecidableEq K] (v : V K) : ℕ :=
  let (a, b, c, d) := v
  weight 1 a b * weight 2 c d + weight 1 a c * weight 2 b d + weight 1 b c * weight 2 a d

private lemma count {K : Type*} [Field K] [DecidableEq K] (h1 : Nat.card (slope K 1) = 3)
    (h2 : Nat.card (slope K 2) = 3) (v : V K) :
    Nat.card { l : Line K // through l v } = hit v := by
  classical
    let A (i : Fin 3) := { u : slope K 1 // (perm i v).1 + u.val * (perm i v).2.1 = 0 }
  let B (i : Fin 3) :=
    { u : slope K 2 // (perm i v).2.2.1 + u.val * (perm i v).2.2.2 = 0 }
  let E : { l : Line K // through l v } ≃ (Σ i : Fin 3, A i × B i) :=
    { toFun := fun ⟨⟨i, r, s⟩, a, b⟩ => ⟨i, ⟨r, a⟩, ⟨s, b⟩⟩,
      invFun := fun ⟨i, ⟨r, a⟩, ⟨s, b⟩⟩ => ⟨⟨i, r, s⟩, a, b⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have f1 : Finite (slope K 1) := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have f2 : Finite (slope K 2) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  rw [Nat.card_congr E, Nat.card_sigma, Fin.sum_univ_three]
  simp only [A, B, Nat.card_prod, weightCard _ _ _ h1, weightCard _ _ _ h2]; rfl

private abbrev Pts (K : Type*) :=
  (K × K × K) ⊕ (K × K) ⊕ K ⊕ Unit

private def coord {K : Type*} [Zero K] [One K] : Pts K → V K
  | .inl (b, c, d) => (1, b, c, d)
  | .inr (.inl (c, d)) => (0, 1, c, d)
  | .inr (.inr (.inl d)) => (0, 0, 1, d)
  | .inr (.inr (.inr _)) => (0, 0, 0, 1)

private lemma coord_inj {K : Type*} [Field K] : Function.Injective (coord (K := K)) := by
  rintro (⟨b, c, d⟩ | ⟨c, d⟩ | d | u) (⟨b', c', d'⟩ | ⟨c', d'⟩ | d' | u') h <;>
    simp_all [coord]

private lemma coord_image {K : Type*} [Field K] (v : V K) :
    (∃ a, coord a = v) ↔ chart v := by
  obtain ⟨a, b, c, d⟩ := v; constructor
  · rintro ⟨v, h⟩; rw [← h]
    rcases v with (⟨b', c', d'⟩ | ⟨c', d'⟩ | d' | u) <;> simp [coord, chart]
  · rintro (rfl | ⟨rfl, rfl | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩⟩)
    · exact ⟨.inl (b, c, d), rfl⟩
    · exact ⟨.inr (.inl (c, d)), rfl⟩
    · exact ⟨.inr (.inr (.inl d)), rfl⟩
    · exact ⟨.inr (.inr (.inr ())), rfl⟩

private def fiber {K : Type*} [Field K] [DecidableEq K] (k : ℕ) (v : V K) : Bool :=
  decide (cubic v = 0 ∧ hit v = k)

private lemma scan {K : Type*} [Field K] [Fintype K] [DecidableEq K] (k : ℕ) :
    Nat.card { v : V K // chart v ∧ cubic v = 0 ∧ hit v = k } =
      ((univ : Finset (Pts K)).filter fun a => fiber k (coord a)).card := by
  classical
  let S := ((univ : Finset (Pts K)).filter fun a => fiber k (coord a))
  let f : S → { v : V K // chart v ∧ cubic v = 0 ∧ hit v = k } := fun a =>
    ⟨coord a.val, (coord_image _).mp ⟨a.val, rfl⟩,
      of_decide_eq_true (mem_filter.mp a.property).2⟩
  rw [← Nat.card_eq_of_bijective f ?_, Nat.card_eq_fintype_card, Fintype.card_coe]
  constructor
  · intro u v h; exact Subtype.ext (coord_inj (congrArg Subtype.val h))
  · rintro ⟨v, h, z⟩; obtain ⟨x, rfl⟩ := (coord_image _).mpr h
    exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, decide_eq_true z⟩⟩, rfl⟩

private lemma transport {k L : Type*} [Field k] [Field L] [DecidableEq k] [DecidableEq L]
    (f : k →+* L) (x : V k) : hit (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2) = hit x := by
  have w (d u v : k) : weight (f d) (f u) (f v) = weight d u v := by
    unfold weight
    simp only [← map_pow, ← map_mul, ← map_add, map_eq_zero_iff f f.injective]
  obtain ⟨a, b, c, d⟩ := x; dsimp only [hit]; rw [← f.map_one, ← map_ofNat f 2]
  simp only [w]

private instance instCubicPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private instance instCubicPrimeThirtyOne : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private lemma table7 :
    ∀ i : Fin 4,
      ((univ : Finset (Pts (ZMod 7))).filter fun a => fiber i.val (coord a)).card =
        (![27, 0, 0, 9] : Fin 4 → ℕ) i :=
  by decide +kernel

private lemma table31 :
    ∀ i : Fin 4,
      ((univ : Finset (Pts (ZMod 31))).filter fun a => fiber i.val (coord a)).card =
        (![432, 648, 81, 18] : Fin 4 → ℕ) i :=
  by decide +kernel

private lemma full (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Nat.card { v : V K // chart v ∧ cubic v = 0 } =
      ((univ : Finset (Pts K)).filter fun a => cubic (coord a) = 0).card := by
  classical
  let S := ((univ : Finset (Pts K)).filter fun a => cubic (coord a) = 0)
  let f : S → { v : V K // chart v ∧ cubic v = 0 } := fun a =>
    ⟨coord a.val, (coord_image _).mp ⟨a.val, rfl⟩, (mem_filter.mp a.property).2⟩
  rw [← Nat.card_eq_of_bijective f ?_, Nat.card_eq_fintype_card, Fintype.card_coe]
  constructor
  · intro u v h; exact Subtype.ext (coord_inj (congrArg Subtype.val h))
  · rintro ⟨v, h, z⟩; obtain ⟨x, rfl⟩ := (coord_image _).mpr h
    exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, z⟩⟩, rfl⟩

private lemma tot7 : Nat.card { v : V (ZMod 7) // chart v ∧ cubic v = 0 } = 36 := by
  rw [full]; decide +kernel

private lemma tot31 : Nat.card { v : V (ZMod 31) // chart v ∧ cubic v = 0 } = 1179 := by
  rw [full]; decide +kernel

private lemma liftCount {K : Type*} [Field K] [Finite K] [DecidableEq K] {L : Type*}
    [Finite L] (red : L → { v : V K // chart v ∧ cubic v = 0 }) (m : ℕ)
    (uniform : ∀ v, Nat.card { x : L // red x = v } = m) (i : ℕ) :
    Nat.card { x : L // hit (red x).val = i } =
      m * Nat.card { v : V K // chart v ∧ cubic v = 0 ∧ hit v = i } := by
  classical
  let S := { v : V K // chart v ∧ cubic v = 0 ∧ hit v = i }
  let U := { x : L // hit (red x).val = i }
  let f : U → S := fun x =>
    ⟨(red x.val).val, (red x.val).property.1, (red x.val).property.2, x.property⟩
  let instIncidenceChart : Fintype S := Fintype.ofFinite _
  have card (s : S) : Nat.card { x : U // f x = s } = m := by
    let v : { v : V K // chart v ∧ cubic v = 0 } := ⟨s.val, s.property.1, s.property.2.1⟩
    let g : { x : U // f x = s } → { x : L // red x = v } := fun x =>
      ⟨x.val.val, Subtype.ext (congrArg (fun s : S => s.val) x.property)⟩
    refine (Nat.card_eq_of_bijective g ?_).trans (uniform v); constructor
    · intro x y h
      exact
        Subtype.ext (Subtype.ext (congrArg (fun a : { x : L // red x = v } => a.val) h))
    · rintro ⟨x, h⟩; have z : (red x).val = s.val := congrArg Subtype.val h
      exact ⟨⟨⟨x, by rw [z]; exact s.property.2.2⟩, Subtype.ext z⟩, rfl⟩
  change Nat.card U = m * Nat.card S
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [card, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact mul_comm ..

/-- **Geometric lines through points of a diagonal cubic.**
The specialization $x^3+y^3+z^3+2w^3=0$ is derived here. For each of the
three partitions into pairs the line equations are $a+rb=0$, $c+sw=0$,
where $(a,b,c)$ is $(x,y,z)$, $(x,z,y)$ or $(y,z,x)$ and $r^3=1$, $s^3=2$.
Three distinct roots of each equation give $27$ distinct line loci on the
surface. With the geometric count of $27$ lines on a smooth cubic, these
exhaust its lines. Each pair contributes zero slopes if the sum of its two
weighted cubes is nonzero, three if both coordinates vanish, and one otherwise.

Over $\mathbf F_7$ there are $36$ points: $27$ lie on no line and nine
on three each, although none of the lines is rational. Over $\mathbf F_{31}$
all $27$ lines are rational. Of $1179$ points, respectively $432,648,81,18$
lie on exactly $0,1,2,3$ lines. The point $(-1:-1:0:1)$ avoids all lines
at both primes. Assuming the usual $p^{2k-2}$ smooth projective lifts of
each point modulo $p^k$, multiply each frequency by $p^{2k-2}$ to count
incidences of the reductions, not incidences of the lifts themselves.

Source: A. Várilly-Alvarado, [Arithmetic of del Pezzo surfaces](https://math.rice.edu/~av15/Files/LeidenLectures.pdf#page=8),
Table 1 and Remark 1.11, pp. 6–8. The notes give the geometric line count
and the cubic model; the diagonal equation and its arithmetic are derived here. -/
public theorem rational_line_incidence_on_the_cubic_with_last_coefficient_two :
    let V (K : Type) := K × K × K × K
    let C {K : Type} [Field K] (v : V K) :=
      v.1 ^ 3 + v.2.1 ^ 3 + v.2.2.1 ^ 3 + 2 * v.2.2.2 ^ 3
    let ch {K : Type} [Field K] (v : V K) :=
      v.1 = 1 ∨
        v.1 = 0 ∧ (v.2.1 = 1 ∨ v.2.1 = 0 ∧ (v.2.2.1 = 1 ∨ v.2.2.1 = 0 ∧ v.2.2.2 = 1))
    let wt {K : Type} [Field K] [DecidableEq K] (d a b : K) :=
      if a ^ 3 + d * b ^ 3 = 0 then (if b = 0 then 3 else 1) else 0
    let H {K : Type} [Field K] [DecidableEq K] (v : V K) :=
      let (a, b, c, d) := v
      wt 1 a b * wt 2 c d + wt 1 a c * wt 2 b d + wt 1 b c * wt 2 a d
    let L (K : Type) [Field K] := Fin 3 × { u : K // u ^ 3 = 1 } × { u : K // u ^ 3 = 2 }
    let onLine {K : Type} [Field K] (l : L K) (v : V K) :=
      let (x, y, z, w) := v
      let (a, b, c, d) :=
        if l.1 = 0 then v else if l.1 = 1 then (x, z, y, w) else (y, z, x, w)
      a + l.2.1.val * b = 0 ∧ c + l.2.2.val * d = 0
    (∀ (K : Type) [Field K] [DecidableEq K],
        Nat.card { u : K // u ^ 3 = 1 } = 3 →
          Nat.card { u : K // u ^ 3 = 2 } = 3 →
            Nat.card (L K) = 27 ∧
              Function.Injective (onLine (K := K)) ∧
                (∀ (l : L K) (v : V K), onLine l v → C v = 0) ∧
                  ∀ v, Nat.card { l : L K // onLine l v } = H v) ∧
      (∀ (k F : Type) [Field k] [Field F] [DecidableEq k] [DecidableEq F] (f : k →+* F)
          (v : V k), H (f v.1, f v.2.1, f v.2.2.1, f v.2.2.2) = H v) ∧
        (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
        let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
        let S (K : Type) [Field K] := { v : V K // ch v ∧ C v = 0 }
        let N (K : Type) [Field K] [DecidableEq K] (i : ℕ) :=
          Nat.card { v : V K // ch v ∧ C v = 0 ∧ H v = i }
        Nat.card (L (ZMod 7)) = 0 ∧
          Nat.card (L (ZMod 31)) = 27 ∧
            Nat.card (S (ZMod 7)) = 36 ∧
              Nat.card (S (ZMod 31)) = 1179 ∧
                (∀ i : Fin 4,
                    N (ZMod 7) i = (![27, 0, 0, 9] : Fin 4 → ℕ) i ∧
                      N (ZMod 31) i = (![432, 648, 81, 18] : Fin 4 → ℕ) i) ∧
                  H ((-1, -1, 0, 1) : V (ZMod 7)) = 0 ∧
                    H ((-1, -1, 0, 1) : V (ZMod 31)) = 0 ∧
                      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (T : Type)
                        [Finite T] (red : T → S K) (k : ℕ),
                        (∀ s,
                            Nat.card { t : T // red t = s } =
                              Fintype.card K ^ (2 * k - 2)) →
                          ∀ i : ℕ,
                            Nat.card { t : T // H (red t).val = i } =
                              Fintype.card K ^ (2 * k - 2) * N K i) := by
  intro _ _ _ _ _ _ _; refine ⟨?_, fun _ _ _ _ _ _ f v => transport f v, ?_⟩
  · intro K _ _ a b; refine ⟨?_, distinct, onCubic, count a b⟩
    change Nat.card (Line K) = _; rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, a, b]
  · intro _ _ _ _
    refine
      ⟨?_, ?_, tot7, tot31, ?_, by decide, by decide, fun _ _ _ _ _ _ red k h i =>
        liftCount red _ h i⟩
    · change Nat.card (Line (ZMod 7)) = 0; rw [Nat.card_eq_fintype_card]; decide +kernel
    · change Nat.card (Line (ZMod 31)) = 27; rw [Nat.card_eq_fintype_card]; decide +kernel
    · intro i
      exact
        ⟨(scan (K := ZMod 7) i.val).trans (table7 i),
          (scan (K := ZMod 31) i.val).trans (table31 i)⟩


end DiagonalLineIncidence
