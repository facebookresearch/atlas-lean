/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The projective pencil of two codewords

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for |supp(u)∪supp(v)|≥d+d/q for two independent codewords.
Here the projective weight profile gives the rounded bound, an exact defect and attainment
examples. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.TwoWordSupportPencil

open Finset

variable {F I : Type*} [Field F]

/-- **Normalized representatives of the pencil.**
For two words $u,v$ over a field, `none` labels $v$, and the field element $a$ labels $u-av$.
For independent words these are the representatives of the lines in their plane, obtained by
normalizing the first nonzero coefficient to one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks about the support of two independent codewords. The
representatives v and u−av used here parametrize the q+1 lines in their span; the exercise does
not prescribe these labels. -/
def word (u v : I → F) : Option F → (I → F)
  | none => v
  | some a => u - a • v

/-- **The missing direction at a coordinate.**
If $v_i\ne0$ the representative with slope $u_i/v_i$ vanishes at $i$; if $v_i=0$ the missing
direction is infinity. This only specifies a unique vanishing direction when the pair of
entries is not identically zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for a lower bound on the support union. The
missing-direction map used here classifies an active coordinate by the unique representative
vanishing there, including the direction at infinity. -/
def missing [DecidableEq F] (u v : I → F) (i : I) : Option F :=
  if v i = 0 then none else some (u i / v i)

/-- **Union of the two supports.**
For a finite coordinate set, retain the positions at which at least one of the two field words
is nonzero. A common zero column contributes to no weight or support count.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, counts coordinates where either codeword is nonzero. Here that
union is defined on a finite coordinate type, excluding common zero columns. -/
def active [Fintype I] [DecidableEq F] (u v : I → F) : Finset I :=
  univ.filter fun i ↦ u i ≠ 0 ∨ v i ≠ 0

/-- **Coordinate incidence in the pencil.**
For any two field words, at any coordinate the representative in direction $s$ is nonzero
exactly if the column is active and $s$ is not its missing direction. Thus an active column
contributes to all but one of the directions, even when one entry in the column is zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks only for the support bound. Here a coordinate-level iff says
an active column contributes in every projective direction except its missing one, without
requiring independence for the identity. -/
theorem incidence [DecidableEq F] (u v : I → F) (s : Option F) (i : I) :
    word u v s i ≠ 0 ↔ (u i ≠ 0 ∨ v i ≠ 0) ∧ missing u v i ≠ s := by
  cases s with
  | none => by_cases h : v i = 0 <;> simp [word, missing, h]
  | some a =>
    by_cases h : v i = 0
    · simp [word, missing, h]
    · simp [word, missing, h, sub_ne_zero, div_eq_iff h]

/-- **Exact directional weight and summed profile.**
For two words on a finite coordinate set over a field of size $q$, put $U$ for their support
union. The weight for direction $s$ is $|U|$ minus the number of active coordinates missing
$s$. Summing the $q+1$ weights gives $q|U|$. This counting identity does not need independence.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for a support inequality for independent words. Here an
exact directional formula gives total pencil weight q|U| for any pair over a q-element field,
even a dependent pair. -/
theorem profile [Fintype I] [Fintype F] [DecidableEq F] (u v : I → F) :
    let U := active u v
    (∀ s, hammingNorm (word u v s) + #(U.filter fun i ↦ missing u v i = s) = U.card) ∧
      ∑ s, hammingNorm (word u v s) = Fintype.card F * U.card := by
  intro U
  have H s : hammingNorm (word u v s) + #(U.filter fun i ↦ missing u v i = s) = U.card := by
    have he : hammingNorm (word u v s) = #(U.filter fun i ↦ missing u v i ≠ s) := by
      unfold hammingNorm; congr 1; ext i; simp [U, active, incidence]
    rw [he, add_comm]; exact card_filter_add_card_filter_not ..
  refine ⟨H, ?_⟩
  have ht := sum_congr (s₁ := univ) rfl (fun s _ ↦ H s)
  have hc : ∑ j, #(U.filter fun i ↦ missing u v i = j) = U.card := by
    simpa using sum_card_fiberwise_eq_card_filter U univ (missing u v)
  simp only [sum_add_distrib, hc, sum_const, card_univ, Fintype.card_option, nsmul_eq_mul,
    Nat.cast_id, add_mul, one_mul] at ht
  omega

private theorem weights [Fintype I] [DecidableEq F] (C : LinearCode F I) (u v : I → F)
    (hu : u ∈ C) (hv : v ∈ C) (hi : LinearIndependent F ![u, v]) {d : ℕ}
    (hd : (d : ℕ∞) ≤ C.minDist) (s : Option F) : d ≤ hammingNorm (word u v s) := by
  have H := linearIndependent_fin2.mp hi
  have H' : v ≠ 0 ∧ ∀ a : F, a • v ≠ u := H
  have hm : word u v s ∈ C := by cases s <;> first | exact hv | exact C.sub_mem hu (C.smul_mem _ hv)
  have hn : word u v s ≠ 0 := by
    cases s with
    | none => exact H'.1
    | some a => exact sub_ne_zero.mpr (H'.2 a).symm
  rw [LinearCode.minDist_eq_minWeight] at hd
  exact_mod_cast hd.trans (LinearCode.minWeight_le hm hn)

/-- **Support bound with exact projective defect.**
For a finite linear code over a field of size $q$, suppose $d$ is a lower bound on its minimum
distance and $u,v$ are independent codewords. Their support union $U$ has size at least
$d+\lceil d/q\rceil$. The sum of the $q+1$ directional excess weights over $d$ is exactly the
difference between $q|U|$ and $(q+1)d$, with no rounding in this second identity.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for d+d/q at the actual distance d. Here any distance lower
bound suffices, integrality gives d+ceil(d/q), and the unrounded defect q|U|−(q+1)d equals the
summed directional excess. -/
theorem support_bound [Fintype I] [Fintype F] [DecidableEq F] (C : LinearCode F I) (u v : I → F)
    (hu : u ∈ C) (hv : v ∈ C) (hi : LinearIndependent F ![u, v]) {d : ℕ}
    (hd : (d : ℕ∞) ≤ C.minDist) :
    let q := Fintype.card F
    let N := (active u v).card
    d + (d ⌈/⌉ q) ≤ N ∧ (∑ s, (hammingNorm (word u v s) - d)) + (q+1)*d = q*N := by
  intro q N
  let w := fun s ↦ hammingNorm (word u v s)
  have hw s : d ≤ w s := weights C u v hu hv hi hd s
  have he := sum_congr (s₁ := univ) rfl fun s _ ↦ Nat.sub_add_cancel (hw s)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_option, nsmul_eq_mul] at he
  have hp : ∑ s, w s = q*N := (profile u v).2
  rw [hp] at he
  change (∑ s, (w s - d)) + (q + 1) * d = q * N at he
  refine ⟨?_, he⟩
  have hq : 0 < q := Fintype.card_pos
  have hle : (q+1)*d ≤ q*N := by omega
  have hdN : d ≤ N := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right d (by omega : q ≤ q+1)).trans hle) hq
  suffices d ⌈/⌉ q ≤ N - d by omega
  rw [ceilDiv_le_iff_le_mul hq, Nat.mul_sub]
  rw [add_mul, one_mul] at hle; omega

/-- **Equality after rounding.**
For two independent words of a finite $q$-ary linear code of minimum distance at least $d$,
the support bound is an equality exactly when the total excess of the pencil weights over $d$
is less than $q$. In particular, rounded equality need not force a constant weight profile.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for the inequality only. Here equality after ceiling is
equivalent to total directional excess <q, not to every directional weight equaling d. -/
theorem equality_iff [Fintype I] [Fintype F] [DecidableEq F] (C : LinearCode F I) (u v : I → F)
    (hu : u ∈ C) (hv : v ∈ C) (hi : LinearIndependent F ![u, v]) {d : ℕ}
    (hd : (d : ℕ∞) ≤ C.minDist) :
    let q := Fintype.card F
    (active u v).card = d + (d ⌈/⌉ q) ↔ ∑ s, (hammingNorm (word u v s) - d) < q := by
  intro q
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨hb, he⟩ := support_bound C u v hu hv hi hd
  change _ + (q+1)*d = q*(active u v).card at he
  rw [add_mul, one_mul] at he
  have hlow : d ≤ q*(d ⌈/⌉ q) := (ceilDiv_le_iff_le_mul hq).mp le_rfl
  constructor
  · intro H
    rw [H, mul_add] at he
    cases hh : d ⌈/⌉ q with
    | zero => rw [hh, mul_zero] at he; omega
    | succ k =>
      have hk : ¬ d ≤ q*k := fun h ↦ by have := (ceilDiv_le_iff_le_mul hq).mpr h; omega
      rw [hh, Nat.mul_succ] at he; omega
  · intro H
    apply le_antisymm _ hb
    by_contra! hn
    have HN : q * (d + (d ⌈/⌉ q) + 1) ≤ q * (active u v).card :=
      Nat.mul_le_mul_left q (Nat.succ_le_of_lt hn)
    rw [Nat.mul_succ, mul_add] at HN; omega

private theorem normalized {u v c : I → F} (hc : c ∈ Submodule.span F ({u,v} : Set (I → F)))
    (hn : c ≠ 0) : ∃ (s : Option F) (r : F), r ≠ 0 ∧ c = r • word u v s := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hc
  by_cases ha : a = 0
  · subst a; simp only [zero_smul, zero_add] at hn ⊢
    exact ⟨none, b, fun hb ↦ hn (by simp [hb]), rfl⟩
  · refine ⟨some (-b / a), a, ha, ?_⟩
    ext i
    change a * u i + b * v i = a * (u i - -b / a * v i)
    field_simp; ring

/-- **Each nonzero plane word has exactly one projective direction.**
For any field and two independent words, each nonzero element of their span is a nonzero
scalar multiple of a representative, and the label of that representative is unique. Thus the
pencil counts lines in the actual span, not a multiset with repeated directions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, assumes independence. Here projective normalization is proved for
every nonzero word in the two-dimensional span over any field; no such parametrization is
requested in the exercise. -/
theorem unique_direction (u v : I → F) (hi : LinearIndependent F ![u, v]) {c : I → F}
    (hc : c ∈ Submodule.span F ({u, v} : Set (I → F))) (hn : c ≠ 0) :
    ∃! s : Option F, ∃ r : F, r ≠ 0 ∧ c = r • word u v s := by
  obtain ⟨s, r, hr, he⟩ := normalized hc hn
  refine ⟨s, ⟨r, hr, he⟩, ?_⟩
  rintro t ⟨k, hk, h⟩
  let a (z : Option F) := z.elim (0 : F) (fun _ ↦ 1)
  let b (z : Option F) := z.elim (1 : F) Neg.neg
  have coeff (z : Option F) (x : F) :
      x • word u v z = (x * a z) • u + (x * b z) • v := by
    cases z <;> simp [a, b, word, mul_smul, sub_eq_add_neg]
  rw [coeff] at h he
  obtain ⟨ha, hb⟩ := hi.eq_of_pair (h.symm.trans he)
  cases t <;> cases s <;> simp_all [a, b]

/-- **Distance from the most frequent missing direction.**
For independent words $u,v$ over a finite field with a finite coordinate set, suppose $s$ is
a direction missed by as many active columns as any other direction. The minimum distance of
their span equals $|U|$ minus this multiplicity, where $U$ is the support union. No ambient
code distance is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks about ambient-code distance and support size. Here the
plane’s own minimum distance is computed exactly from the largest multiplicity of a missing
direction, without an ambient distance assumption. -/
theorem plane_distance [Fintype I] [Finite F] [DecidableEq F] (u v : I → F)
    (hi : LinearIndependent F ![u, v]) (s : Option F)
    (hs : ∀ z, #((active u v).filter fun i ↦ missing u v i = z) ≤
      #((active u v).filter fun i ↦ missing u v i = s)) :
    let C : LinearCode F I := Submodule.span F {u,v}
    C.minDist = ↑((active u v).card - #((active u v).filter fun i ↦ missing u v i = s)) := by
  intro C
  let : Fintype F := Fintype.ofFinite _
  have H := (profile u v).1
  have he : (active u v).card - #((active u v).filter fun i ↦ missing u v i = s) =
      hammingNorm (word u v s) := by have := H s; omega
  rw [he, LinearCode.minDist_eq_minWeight]
  have H' : v ≠ 0 ∧ ∀ a : F, a • v ≠ u := linearIndependent_fin2.mp hi
  have hv : v ∈ C := Submodule.subset_span (by simp)
  have hu : u ∈ C := Submodule.subset_span (by simp)
  apply le_antisymm
  · apply LinearCode.minWeight_le
    · cases s <;> first | exact hv | exact C.sub_mem hu (C.smul_mem _ hv)
    · cases s with
      | none => exact H'.1
      | some a => exact sub_ne_zero.mpr (H'.2 a).symm
  · apply LinearCode.le_minWeight_iff.mpr
    intro c hc hn
    obtain ⟨z, r, hr, rfl⟩ := normalized hc hn
    rw [hammingNorm_smul (k := r) (fun _ ↦ show IsSMulRegular F r from mul_right_injective₀ hr)
      (word u v z)]
    exact_mod_cast (show hammingNorm (word u v s) ≤ hammingNorm (word u v z) by
      have := H s; have := H z; have := hs z; omega)

/-- **Sharp simplex plane over every finite field.**
Use the $q+1$ directions themselves as coordinates over a field of size $q$. Take the two rows
with column $(1,0)$ at infinity and $(a,1)$ at label $a$. They are independent, cover all
$q+1$ positions, and have span of minimum distance $q$. Every pencil representative has weight
$q$, so the support bound is attained without a rounding defect.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.23, p. 451, asks for a lower bound, not extremizers. Here a q+1-coordinate
simplex plane is constructed in which every direction has weight q, attaining the bound over
every finite field. -/
theorem simplex (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    let u : Option F → F := fun j ↦ j.elim 1 id
    let v : Option F → F := fun j ↦ j.elim 0 (fun _ ↦ 1)
    let C : LinearCode F (Option F) := Submodule.span F {u,v}
    LinearIndependent F ![u, v] ∧ (active u v).card = Fintype.card F + 1 ∧
      (∀ s, hammingNorm (word u v s) = Fintype.card F) ∧ C.minDist = Fintype.card F := by
  intro u v C
  have hi : LinearIndependent F ![u, v] := by
    apply linearIndependent_fin2.mpr
    change v ≠ 0 ∧ ∀ a : F, a • v ≠ u
    exact ⟨fun h ↦ one_ne_zero (congrFun h (some 0)), fun a h ↦ by
      simpa [u, v] using congrFun h none⟩
  have ha : active u v = univ := by ext j; cases j <;> simp [active, u, v]
  have hm j : missing u v j = j := by cases j <;> simp [missing, u, v]
  have hf s : #((active u v).filter fun j ↦ missing u v j = s) = 1 := by
    have hset : (active u v).filter (fun j ↦ missing u v j = s) = {s} := by ext j; simp [ha, hm]
    rw [hset, card_singleton]
  have hc : (active u v).card = Fintype.card F + 1 := by simp [ha]
  refine ⟨hi, hc, fun s ↦ ?_, ?_⟩
  · have h := (profile u v).1 s; rw [hf, hc] at h; omega
  · have h := plane_distance u v hi none (by simp [hf])
    simpa [hc, hf] using h

end Cslib.CodingTheory.TwoWordSupportPencil
