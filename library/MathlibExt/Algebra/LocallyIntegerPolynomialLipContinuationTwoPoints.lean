/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Lifts
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.Polynomial.LowDegreeInterpolant

/-!
# Continuation of locally integer polynomial functions at two points

If the interpolants of `f` on `X ∪ {a}` and `X ∪ {b}` have integer coefficients, then some
`g : ℤ → ℤ` agrees with `f` on `X ∪ {a, b}` and is locally integer polynomial on both
`X ∪ V ∪ {a}` and `X ∪ V ∪ {b}`, where `V = {x : ℤ | Int.gcd (x - a) (a - b) = 1}`.
The construction successively extends a pair of integer polynomials using Bézout's identity.
Nonintegrality of the combined interpolant forces the absolute difference of the distinguished
points to be at least two.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 8 (`integers-2025-A41-thm-8`).
-/

open Polynomial

namespace MetaMathlibExt

private theorem continuation_step (S : Finset ℤ) (a b v : ℤ) (p q : ℤ[X])
    (hv : Int.gcd (v - a) (a - b) = 1)
    (hpq : ∀ x ∈ S, p.eval x = q.eval x) :
    ∃ pq : ℤ[X] × ℤ[X],
      (∀ x ∈ insert a S, pq.1.eval x = p.eval x) ∧
      (∀ x ∈ insert b S, pq.2.eval x = q.eval x) ∧ pq.1.eval v = pq.2.eval v := by
  classical
  let N : ℤ[X] := Lagrange.nodal S id
  have hdvd : N ∣ p - q := by
    by_cases hzero : p - q = 0
    · simp [hzero]
    · apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hzero S.val).mpr
      exact Finset.val_le_iff_val_subset.mpr fun x hx =>
        (Polynomial.mem_roots hzero).mpr (by simp [hpq x hx])
  obtain ⟨r, hr⟩ := hdvd
  let A := Int.gcdA (v - a) (a - b)
  let B := Int.gcdB (v - a) (a - b)
  have hbez : (v - a) * (A - B) + (v - b) * B = 1 := by
    have h := Int.gcd_eq_gcd_ab (v - a) (a - b)
    rw [hv] at h
    dsimp [A, B]
    linear_combination -h
  let k := -r.eval v * (A - B)
  let l := r.eval v * B
  refine ⟨(p + C k * N * (Polynomial.X - C a),
    q + C l * N * (Polynomial.X - C b)), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp [show N.eval x = 0 from Lagrange.eval_nodal_at_node (v := id) hx]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simp [show N.eval x = 0 from Lagrange.eval_nodal_at_node (v := id) hx]
  · have he := congrArg (fun t : ℤ[X] => t.eval v) hr
    simp only [eval_sub, eval_mul] at he
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
    dsimp [k, l]
    linear_combination he - N.eval v * r.eval v * hbez

private theorem continuation_extension (X : Finset ℤ) (a b : ℤ) (f : ℤ → ℤ)
    (p q : ℤ[X]) (hp : ∀ x ∈ insert a X, p.eval x = f x)
    (hq : ∀ x ∈ insert b X, q.eval x = f x) :
    ∃ g : ℤ → ℤ, (∀ x ∈ insert a (insert b X), g x = f x) ∧
      (insert a ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})).domRestrict g ∈
        lipSubring (insert a ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})) ∧
      (insert b ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})).domRestrict g ∈
        lipSubring (insert b ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})) := by
  classical
  let e (n : ℕ) : ℤ := (Encodable.decode n).getD 0
  let S (n : ℕ) : Finset ℤ := X ∪
    (((Finset.range n).image e).filter fun x => Int.gcd (x - a) (a - b) = 1)
  have hS0 : S 0 = X := by simp [S]
  have hXS (n : ℕ) : X ⊆ S n := Finset.subset_union_left
  have hmono : Monotone S := by
    intro m n hmn x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · rcases Finset.mem_filter.mp hx with ⟨hx, hv⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.image_subset_image (Finset.range_mono hmn) hx, hv⟩)
  have hsucc (n : ℕ) : S (n + 1) =
      if Int.gcd (e n - a) (a - b) = 1 then insert (e n) (S n) else S n := by
    by_cases hv : Int.gcd (e n - a) (a - b) = 1 <;>
      simp [S, Finset.range_add_one, Finset.filter_insert, hv, Finset.union_insert]
  have hstage (x : ℤ) (hx : Int.gcd (x - a) (a - b) = 1) :
      x ∈ S (Encodable.encode x + 1) := by
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨?_, hx⟩
    have he : e (Encodable.encode x) = x := by
      change (Encodable.decode (Encodable.encode x)).getD 0 = x
      rw [Encodable.encodek]
      rfl
    exact Finset.mem_image.mpr ⟨Encodable.encode x, Finset.mem_range.mpr (Nat.lt_succ_self _), he⟩
  have extend (n : ℕ) (pq : ℤ[X] × ℤ[X])
      (hc : ∀ x ∈ S n, pq.1.eval x = pq.2.eval x) :
      ∃ pq' : ℤ[X] × ℤ[X],
        (∀ x ∈ insert a (S n), pq'.1.eval x = pq.1.eval x) ∧
        (∀ x ∈ insert b (S n), pq'.2.eval x = pq.2.eval x) ∧
        (∀ x ∈ S (n + 1), pq'.1.eval x = pq'.2.eval x) := by
    by_cases hv : Int.gcd (e n - a) (a - b) = 1
    · obtain ⟨pq', ha, hb, hv'⟩ := continuation_step (S n) a b (e n) pq.1 pq.2 hv hc
      refine ⟨pq', ha, hb, ?_⟩
      rw [hsucc, ite_eq_left hv]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv'
      · rw [ha x (Finset.mem_insert_of_mem hx), hb x (Finset.mem_insert_of_mem hx)]
        exact hc x hx
    · refine ⟨pq, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      simpa only [hsucc, ite_eq_right hv] using hc
  let step (n : ℕ) (pq : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
    if h : ∀ x ∈ S n, pq.1.eval x = pq.2.eval x then (extend n pq h).choose else pq
  have step_spec (n : ℕ) (pq : ℤ[X] × ℤ[X])
      (hc : ∀ x ∈ S n, pq.1.eval x = pq.2.eval x) :
      (∀ x ∈ insert a (S n), (step n pq).1.eval x = pq.1.eval x) ∧
      (∀ x ∈ insert b (S n), (step n pq).2.eval x = pq.2.eval x) ∧
      (∀ x ∈ S (n + 1), (step n pq).1.eval x = (step n pq).2.eval x) := by
    simpa only [step, dite_eq_left hc] using (extend n pq hc).choose_spec
  let P : ℕ → ℤ[X] × ℤ[X] := Nat.rec (p, q) fun n pq => step n pq
  have hP (n : ℕ) :
      (∀ x ∈ insert a X, (P n).1.eval x = f x) ∧
      (∀ x ∈ insert b X, (P n).2.eval x = f x) ∧
      (∀ x ∈ S n, (P n).1.eval x = (P n).2.eval x) := by
    induction n with
    | zero =>
      refine ⟨hp, hq, ?_⟩
      intro x hx
      rw [hS0] at hx
      exact (hp x (Finset.mem_insert_of_mem hx)).trans
        (hq x (Finset.mem_insert_of_mem hx)).symm
    | succ n ih =>
      have hs := step_spec n (P n) ih.2.2
      change (∀ x ∈ insert a X, (step n (P n)).1.eval x = f x) ∧
        (∀ x ∈ insert b X, (step n (P n)).2.eval x = f x) ∧ _
      refine ⟨?_, ?_, hs.2.2⟩
      · intro x hx
        rw [hs.1 x (Finset.insert_subset_insert a (hXS n) hx)]
        exact ih.1 x hx
      · intro x hx
        rw [hs.2.1 x (Finset.insert_subset_insert b (hXS n) hx)]
        exact ih.2.1 x hx
  have stable (m n : ℕ) (hmn : m ≤ n) :
      (∀ x ∈ insert a (S m), (P n).1.eval x = (P m).1.eval x) ∧
      (∀ x ∈ insert b (S m), (P n).2.eval x = (P m).2.eval x) := by
    induction n generalizing m with
    | zero =>
      have hm : m = 0 := by omega
      subst m
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hm
      · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      · have hm' : m ≤ n := Nat.le_of_lt_succ hm
        have hs := step_spec n (P n) (hP n).2.2
        have hi := ih m hm'
        constructor
        · intro x hx
          exact (hs.1 x (Finset.insert_subset_insert a (hmono hm') hx)).trans (hi.1 x hx)
        · intro x hx
          exact (hs.2.1 x (Finset.insert_subset_insert b (hmono hm') hx)).trans (hi.2 x hx)
  let g (x : ℤ) := if x = a then f a else if x = b then f b else
    (P (Encodable.encode x + 1)).1.eval x
  have hga : g a = f a := by simp [g]
  have hgb : g b = f b := by
    by_cases h : b = a <;> simp [g, h]
  have shared (n : ℕ) (x : ℤ) (hx : x ∈ S n) :
      (P n).1.eval x = g x ∧ (P n).2.eval x = g x := by
    have hc := (hP n).2.2 x hx
    by_cases hxa : x = a
    · subst x
      have h := ((hP n).1 a (Finset.mem_insert_self _ _)).trans hga.symm
      exact ⟨h, hc.symm.trans h⟩
    by_cases hxb : x = b
    · subst x
      have h := ((hP n).2.1 b (Finset.mem_insert_self _ _)).trans hgb.symm
      exact ⟨hc.trans h, h⟩
    have hxk : x ∈ S (Encodable.encode x + 1) := by
      by_cases hxX : x ∈ X
      · exact hXS _ hxX
      · exact hstage x (Finset.mem_filter.mp ((Finset.mem_union.mp hx).resolve_left hxX)).2
    have he : (P n).1.eval x = (P (Encodable.encode x + 1)).1.eval x := by
      rcases le_total n (Encodable.encode x + 1) with hn | hn
      · exact ((stable n _ hn).1 x (Finset.mem_insert_of_mem hx)).symm
      · exact (stable _ n hn).1 x (Finset.mem_insert_of_mem hxk)
    have hg : (P n).1.eval x = g x := by simpa only [g, ite_eq_right hxa, ite_eq_right hxb] using he
    exact ⟨hg, hc.symm.trans hg⟩
  have lip (d : ℤ) (r : ℕ → ℤ[X]) (hd : ∀ n, (r n).eval d = g d)
      (hr : ∀ n x, x ∈ S n → (r n).eval x = g x) :
      (insert d ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})).domRestrict g ∈
        lipSubring (insert d ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})) := by
    rw [mem_lipSubring_iff]
    intro T
    let n := T.sup fun x => Encodable.encode (x : ℤ) + 1
    refine ⟨r n, ?_⟩
    intro x hx
    change (r n).eval (x : ℤ) = g x
    rcases Set.mem_insert_iff.mp x.property with hxd | hxU
    · simpa only [hxd] using hd n
    · apply hr n x
      rcases hxU with hxX | hxV
      · exact hXS n hxX
      · exact hmono (Finset.le_sup hx) (hstage x hxV)
  refine ⟨g, ?_, lip a (fun n => (P n).1) (fun n => ?_) (fun n x hx => (shared n x hx).1),
    lip b (fun n => (P n).2) (fun n => ?_) (fun n x hx => (shared n x hx).2)⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hga
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hgb
    · exact (shared 0 x (hS0.symm ▸ hx)).1.symm.trans (hp x (Finset.mem_insert_of_mem hx))
  · exact ((hP n).1 a (Finset.mem_insert_self _ _)).trans hga.symm
  · exact ((hP n).2.1 b (Finset.mem_insert_self _ _)).trans hgb.symm

/-- **LIP continuation at two points.** Let $f : \mathbb{Z} \to \mathbb{Z}$, and for a finite set
$Y \subseteq \mathbb{Z}$ write $f_Y \in \mathbb{Q}[x]$ for the interpolation polynomial of $f$ on
$Y$. For $S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the ring of locally integer
polynomial functions on $S$: the functions $S \to \mathbb{Z}$ whose restriction to every finite
subset of $S$ agrees with a polynomial with integer coefficients. Let $X \subseteq \mathbb{Z}$ be
finite and $a, b \in \mathbb{Z}$ such that $f_{X \cup \{a, b\}}$ does not have integer
coefficients, while $f_{X \cup \{a\}}$ and $f_{X \cup \{b\}}$ both do (this forces $a \ne b$ and
$a, b \notin X$). Put $V = \{x \in \mathbb{Z} : \gcd(x - a, a - b) = 1\}$. Then $|a - b| \ge 2$,
and there is a function $g : \mathbb{Z} \to \mathbb{Z}$ with $g(x) = f(x)$ for all
$x \in X \cup \{a, b\}$ whose restriction to $X \cup V \cup \{a\}$ lies in
$\mathrm{LIP}(X \cup V \cup \{a\})$ and whose restriction to $X \cup V \cup \{b\}$ lies in
$\mathrm{LIP}(X \cup V \cup \{b\})$.

This is the form of Theorem 8 established in its proof in the source.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 8 (`integers-2025-A41-thm-8`). -/
public theorem lip_continuation_two_points (X : Finset ℤ) (a b : ℤ) (f : ℤ → ℤ)
    (hab : interpolationPoly (insert a (insert b X)) f ∉ Polynomial.lifts (Int.castRingHom ℚ))
    (ha : interpolationPoly (insert a X) f ∈ Polynomial.lifts (Int.castRingHom ℚ))
    (hb : interpolationPoly (insert b X) f ∈ Polynomial.lifts (Int.castRingHom ℚ)) :
    2 ≤ |a - b| ∧ ∃ g : ℤ → ℤ, (∀ x ∈ insert a (insert b X), g x = f x) ∧
      (insert a ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})).domRestrict g ∈
        lipSubring (insert a ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})) ∧
      (insert b ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})).domRestrict g ∈
        lipSubring (insert b ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1}))
     := by
  classical
  obtain ⟨p, hp⟩ := (mem_lifts _).mp ha
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hb
  have hpa (x : ℤ) (hx : x ∈ insert a X) : p.eval x = f x := by
    have h := eval_interpolationPoly f hx
    rw [← hp, eval_intCast_map] at h
    exact Int.cast_injective (α := ℚ) h
  have hqb (x : ℤ) (hx : x ∈ insert b X) : q.eval x = f x := by
    have h := eval_interpolationPoly f hx
    rw [← hq, eval_intCast_map] at h
    exact Int.cast_injective (α := ℚ) h
  obtain ⟨g, hg, hga, hgb⟩ := continuation_extension X a b f p q hpa hqb
  refine ⟨?_, g, hg, hga, hgb⟩
  by_contra hdist
  have habs : |a - b| = 0 ∨ |a - b| = 1 := by
    have := abs_nonneg (a - b)
    omega
  let U := insert a ((X : Set ℤ) ∪ {x | Int.gcd (x - a) (a - b) = 1})
  have hbU : b ∈ U := by
    rcases habs with hzero | hone
    · have hba : b = a := (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm
      exact Set.mem_insert_iff.mpr (Or.inl hba)
    · apply Set.mem_insert_of_mem
      apply Or.inr
      change Int.gcd (b - a) (a - b) = 1
      rw [show b - a = -(a - b) by omega, Int.neg_gcd, Int.gcd_self]
      exact Int.ofNat_inj.mp (by simpa only [Int.natCast_natAbs, Nat.cast_one] using hone)
  let S := insert a (insert b X)
  have hSU (x : ℤ) (hx : x ∈ S) : x ∈ U := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Set.mem_insert_iff.mpr (Or.inl rfl)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbU
    · exact Set.mem_insert_of_mem _ (Or.inl hx)
  let T : Finset U := S.attach.image fun x => ⟨x.val, hSU x.val x.property⟩
  obtain ⟨r, hr⟩ := mem_lipSubring_iff.mp hga T
  apply hab
  apply mem_lifts_of_degree_lt_of_eval_eq S _ (degree_interpolationPoly_lt S f) r
  intro x hx
  rw [eval_interpolationPoly f hx]
  have ht : (⟨x, hSU x hx⟩ : U) ∈ T :=
    Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  have he := hr ⟨x, hSU x hx⟩ ht
  change r.eval x = g x at he
  rw [hg x hx] at he
  exact_mod_cast he.symm

end MetaMathlibExt
