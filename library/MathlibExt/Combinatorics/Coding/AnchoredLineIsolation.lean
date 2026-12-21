/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Good anchors for local list isolation on affine lines

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Theorem 7.56 and Claim 7.59, pp. 255–258. The source uses sufficiently large agreement
relative to the degree and field size and the Reed–Solomon list bound for its local
list-corrector. The finite isolation statement here uses explicit hypotheses on the list and its
stability; it does not implement the complete decoder.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.AnchoredLineIsolation

open Finset Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Parameterized affine line.**
Let $V$ be a vector space over a field $F$. For a base point $a$, vector $v$ and scalar $t$, the
point is $a+tv$. The map is constant for $v=0$, a case retained only for the sampling moment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, pp. 257–258; the proof samples a line; here the direction and parameter are explicit. -/
def point (a v : V) (t : F) := a + t • v

private lemma inject_point (a : V) {v : V} (hv : v ≠ 0) :
    Function.Injective (point (F := F) a v) := by
  intro t s h
  apply sub_eq_zero.mp
  have he : (t-s) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
  by_contra hn
  exact hv (by simpa [inv_smul_smul₀ hn] using congrArg (fun z : V ↦ (t-s)⁻¹ • z) he)

variable [Fintype F] [DecidableEq V]

/-- **Geometric point set.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. The image of a nonzero
direction's affine parametrization contains all points on that line; unlike a chart it does not
encode an origin, scale, or chosen anchor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, pp. 257–258; the proof treats lists as attached to lines rather than to
parameter choices; the image is the representation used here. -/
def line (F : Type*) [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [DecidableEq V] (a v : V) := univ.image (point (F := F) a v)

private lemma shift_line (a v : V) (t : F) : line F (point a v t) v = line F a v := by
  ext x; simp only [line, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨s,rfl⟩; exact ⟨t+s, by simp [point, add_smul, add_assoc]⟩
  · rintro ⟨s,rfl⟩; exact ⟨s-t, by simp [point, sub_smul]⟩

private def pairMap {i j : F} (h : i ≠ j) : V × V ≃ V × V where
  toFun z := (point z.1 z.2 i, point z.1 z.2 j)
  invFun z := let v := (j-i)⁻¹ • (z.2-z.1); (z.1-i • v,v)
  left_inv := by
    rintro ⟨a,v⟩
    have he : (j-i)⁻¹ • (point a v j - point a v i) = v := by
      rw [show point a v j - point a v i = (j-i) • v by simp [point, sub_smul],
        inv_smul_smul₀ (sub_ne_zero.mpr h.symm)]
    dsimp only; rw [he]; simp [point]
  right_inv := by
    rintro ⟨a,b⟩
    let v := (j-i)⁻¹ • (b-a)
    have he : (j-i) • v = b-a := smul_inv_smul₀ (sub_ne_zero.mpr h.symm) _
    change (a-i • v+i • v, a-i • v+j • v) = _
    rw [sub_add_cancel, Prod.mk.injEq]; refine ⟨rfl, ?_⟩
    calc
      _ = a + (j-i) • v := by rw [sub_smul]; abel
      _ = _ := by rw [he]; abel

omit [Fintype F] [DecidableEq V] in
private lemma shift_sum [Fintype V] (f : V → ℝ) (v : V) (t : F) :
    ∑ a, f (point a v t) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight (t • v)) f

omit [DecidableEq V] in
/-- **Second moment of affine line samples.** Over a finite field and finite vector space,
for any centered real statistic $f$, the sum of squared line sums over all $(a,v)$ equals
$|V|q\sum_x f(x)^2$. Here $v=0$ is included: at unequal parameters evaluation is a bijection
from $(a,v)$ to an ordered pair of points, including coincident points.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, pp. 257–258; the source uses pairwise sampling and a tail bound; this exact
unconditioned moment is proved here. -/
theorem moment [Fintype V] (f : V → ℝ) (hf : ∑ x, f x = 0) :
    (∑ v : V, ∑ a : V, (∑ t : F, f (point a v t))^2) =
      (Fintype.card V : ℝ) * Fintype.card F * ∑ x, (f x)^2 := by
  classical
  have H (i j : F) : (∑ v : V, ∑ a : V, f (point a v i) * f (point a v j)) =
      if i = j then (Fintype.card V : ℝ) * ∑ x, (f x)^2 else 0 := by
    split
    · rename_i he; subst j; simp_rw [← sq, shift_sum (fun x ↦ (f x)^2)]; simp
    · rename_i he
      rw [sum_comm, ← Fintype.sum_prod_type' (fun a v ↦ f (point a v i) * f (point a v j))]
      change ∑ z, (fun w : V × V ↦ f w.1 * f w.2) (pairMap he z) = 0
      rw [(pairMap he).sum_comp (fun w : V × V ↦ f w.1 * f w.2), Fintype.sum_prod_type]
      simp [← mul_sum, hf]
  let g (v a : V) (i j : F) := f (point a v i) * f (point a v j)
  have ex (v a : V) : (∑ i : F, f (point a v i))^2 = ∑ i : F, ∑ j : F, g v a i j := by
    rw [sq, sum_mul_sum]
  rw [show (∑ v : V, ∑ a : V, (∑ t : F, f (point a v t))^2) =
      ∑ i : F, ∑ j : F, ∑ v : V, ∑ a : V, g v a i j by
    simp_rw [ex, ← Fintype.sum_prod_type' (fun i j ↦ g _ _ i j)]
    simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (F × F)))]
    exact Fintype.sum_prod_type' (fun i j ↦ ∑ v, ∑ a, g v a i j)]
  simp only [g, H, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]; ring

variable [Fintype V]

/-- **Collision points in a line chart.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. Given a fixed chart $e$, a
target polynomial $P$, and a list of rivals $R$, collect chart points where a rival agrees with
$P$. The list is fixed before an anchor is chosen. For a complete list this tests isolation from
every rival.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, pp. 257–258; the proof uses the RS list of other degree-bounded polynomials; here the list is supplied. -/
noncomputable def collisions (e : F → V) (P : F[X]) (R : Finset F[X]) : Finset V := by
  classical exact R.biUnion fun r ↦ (univ.filter fun t ↦ r.eval t = P.eval t).image e

omit [Fintype V] [AddCommGroup V] [Module F V] in
/-- **At most $Ld$ bad parameters on a chart.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. Suppose $P$ and all its
listed rivals have degree at most $d$, no rival equals $P$, and there are at most $L$ rivals. At
most $Ld$ chart points collide. On an injective chart a uniform anchor thus collides with
probability at most $Ld/q$; no independence between rivals is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, p. 258; the book uses its RS list bound and the $d/q$ root estimate; here the
finite union bound uses a supplied list size $L$. -/
theorem collision_bound (e : F → V) (P : F[X]) (R : Finset F[X]) {d L : ℕ}
    (hp : P.natDegree ≤ d) (hr : ∀ r ∈ R, r ≠ P ∧ r.natDegree ≤ d) (hl : R.card ≤ L) :
    (collisions e P R).card ≤ L*d := by
  classical
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ R, d := by
      apply sum_le_sum; intro r h; apply card_image_le.trans
      apply (card_le_degree_of_subset_roots (p := r-P) _).trans
      · simpa using natDegree_sub_le_of_le (hr r h).2 hp
      · intro t ht; apply (mem_roots (sub_ne_zero.mpr (hr r h).1)).mpr
        exact (show (r-P).eval t = 0 by rw [eval_sub, (mem_filter.mp ht).2, sub_self])
    _ ≤ _ := by simpa using Nat.mul_le_mul_right d hl

/-- **Sampled agreement count.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. For an agreement set $A$,
count the field parameters whose point lies in $A$. On a genuine line each point occurs once;
zero directions repeat the base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, pp. 257–258; here we count agreeing parameters. -/
noncomputable def cnt (A : Finset V) (a v : V) : ℝ :=
  ∑ t : F, if point a v t ∈ A then 1 else 0

omit [Fintype V] in
/-- **Agreement does not depend on the chart.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. For a nonzero direction,
the sampled count is exactly the number of agreeing points on the geometric line, without
multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, p. 258; the proof reparametrizes genuine lines. -/
theorem geometric_count (A : Finset V) (a v : V) (hv : v ≠ 0) :
    cnt (F := F) A a v = ((line F a v ∩ A).card : ℝ) := by
  classical
  have he : (univ.filter fun t : F ↦ point a v t ∈ A).image (point a v) = line F a v ∩ A := by
    ext x; simp only [line, mem_image, mem_filter, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,rfl⟩,ht⟩
    · rintro ⟨⟨t,rfl⟩,ht⟩; exact ⟨t,ht,rfl⟩
  rw [← he, card_image_of_injective _ (inject_point a hv)]; simp [cnt]

private lemma poor (A : Finset V) (τ : ℝ) : let q := (Fintype.card F : ℝ)
    let N := (Fintype.card V : ℝ)
    let μ := A.card/N
    τ < μ → (∑ v : V, ∑ a : V, if cnt (F := F) A a v ≤ τ*q then (1:ℝ) else 0) ≤
      N^2 * μ*(1-μ) / (q*(μ-τ)^2) := by
  intro q N μ ht
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let b (x : V) : ℝ := if x ∈ A then 1 else 0
  let f x := b x-μ
  have hb : ∑ x, b x = N*μ := by simp [b, μ]; field_simp
  have hf : ∑ x, f x = 0 := by simp [f, sum_sub_distrib, hb, N]
  have hvar : ∑ x, (f x)^2 = N*μ*(1-μ) := by
    have he x : (f x)^2 = (1-2*μ)*b x + μ^2 := by by_cases h : x ∈ A <;> simp [f,b,h]; ring
    simp only [he, sum_add_distrib, ← mul_sum, hb, sum_const, card_univ, nsmul_eq_mul]
    dsimp [N]; ring
  let c := q*(μ-τ)
  have hc : 0 < c := mul_pos hq (sub_pos.mpr ht)
  have hw v a : (if cnt (F := F) A a v ≤ τ*q then (1:ℝ) else 0)*c^2 ≤
      (∑ t : F, f (point a v t))^2 := by
    have hh : (∑ t : F, f (point a v t)) = cnt (F := F) A a v - q*μ := by
      simp [f,b,cnt,sum_sub_distrib,q]
    rw [hh]; split <;> rename_i h
    · rw [one_mul, ← neg_sq (cnt (F := F) A a v - q*μ)]
      exact pow_le_pow_left₀ hc.le (by dsimp [c]; linarith) 2
    · rw [zero_mul]; exact sq_nonneg _
  have H := sum_le_sum (s := univ) fun v _ ↦ sum_le_sum (s := univ) fun a _ ↦ hw v a
  simp only [← sum_mul, moment f hf, hvar] at H
  apply (le_div_iff₀ (mul_pos hq (sq_pos_of_pos (sub_pos.mpr ht)))).mpr
  apply le_of_mul_le_mul_left (a := q) _ hq
  dsimp [c] at H; change _ ≤ N*q*(N*μ*(1-μ)) at H
  linarith only [H]

private lemma incidence (B : Finset V → Finset V) {b : ℕ} (hb : ∀ S, (B S).card ≤ b)
    (v : V) (hv : v ≠ 0) : (∑ a : V, if a ∈ B (line F a v) then (1:ℝ) else 0) ≤
      (Fintype.card V : ℝ)*b/Fintype.card F := by
  let f (a : V) : ℝ := if a ∈ B (line F a v) then 1 else 0
  have H a : (∑ t : F, f (point a v t)) ≤ (b:ℝ) := by
    let T := univ.filter fun t : F ↦ point a v t ∈ B (line F a v)
    have he : T.card ≤ (B (line F a v)).card := by
      apply card_le_card_of_injOn (point (F := F) a v) _ (inject_point a hv).injOn
      exact fun _ ht ↦ (mem_filter.mp ht).2
    simpa [f, shift_line, T] using (show (T.card : ℝ) ≤ b by exact_mod_cast he.trans (hb _))
  have hh := sum_le_sum (s := univ) (fun a _ ↦ H a)
  rw [sum_comm] at hh; simp only [shift_sum, sum_const, card_univ, nsmul_eq_mul] at hh
  change (∑ a, f a) ≤ _; apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rwa [mul_comm]

/-- **Bad incident directions at an anchor.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. Discard the zero direction.
A nonzero direction fails if the agreement count is at most $q\tau$ or the anchor is a collision
point of its geometric line. In applications $A=\{x:g(x)=p(x)\}$ and $B(S)$ comes from the rival
list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, pp. 257–258; this counts both failure modes with a general threshold instead of the book's $\varepsilon/2$. -/
noncomputable def bad (A : Finset V) (B : Finset V → Finset V) (τ : ℝ) (y : V) : Finset V :=
  (univ.erase (0 : V)).filter fun v ↦ cnt (F := F) A y v ≤ τ*Fintype.card F ∨ y ∈ B (line F y v)

/-- **Joint failures imply few bad anchors.** Let $A$ have density $\mu>\tau$ on $N>1$ points
in a finite vector space over $q$ elements. Fix one chart and a target polynomial per geometric
line, with at most $L$ other polynomials, all of degree at most $d$. For any $\theta>0$, the
fraction of anchors failing on at least a $\theta$ fraction of nonzero directions is at most
$[N\mu(1-\mu)/((N-1)q(\mu-\tau)^2)+Ld/q]/\theta$. Below this cutoff both agreement and
isolation hold simultaneously on more than $1-\theta$ of the directions. The factor $N/(N-1)$
pays for removing zero directions after the second moment. At $\theta=1/12$ a bracket at most
$1/24$ gives at least half good anchors. Completeness of the list then excludes every rival.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, pp. 257–258, in Theorem 7.56, pp. 255–258; the book uses agreement above
$\varepsilon=c\sqrt{d/q}$ for sufficiently large $c$, yielding half the anchors and $>11/12$ good
lines. Here the list bound and numerical margin are inputs; no RS algorithm or local
list-corrector is constructed. -/
theorem anchors (A : Finset V) (e : Finset V → F → V) (P : Finset V → F[X])
    (R : Finset V → Finset F[X]) {d L : ℕ} (hp : ∀ S, (P S).natDegree ≤ d)
    (hr : ∀ S r, r ∈ R S → r ≠ P S ∧ r.natDegree ≤ d) (hl : ∀ S, (R S).card ≤ L)
    {τ θ : ℝ} (hθ : 0 < θ) (hN : 1 < Fintype.card V) :
    let N := (Fintype.card V : ℝ)
    let q := (Fintype.card F : ℝ)
    let μ := A.card/N
    let B := fun S ↦ collisions (e S) (P S) (R S)
    τ < μ → (#{y : V | θ*(N-1) ≤ ((bad (F := F) A B τ y).card : ℝ)} : ℝ)/N ≤
      (N*μ*(1-μ)/((N-1)*q*(μ-τ)^2) + L*d/q)/θ := by
  intro N q μ B ht
  let D := univ.erase (0 : V)
  have hn : 1 < N := by dsimp [N]; exact_mod_cast hN
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hD : (D.card : ℝ) = N-1 := by simp [D, N, Nat.cast_sub (show 1 ≤ Fintype.card V by omega)]
  let w v y : ℝ := if cnt (F := F) A y v ≤ τ*q then 1 else 0
  let c v y : ℝ := if y ∈ B (line F y v) then 1 else 0
  have hb S : (B S).card ≤ L*d := collision_bound _ _ _ (hp S) (hr S) (hl S)
  have hc : (∑ v ∈ D, ∑ y, c v y) ≤ (N-1)*(N*(L*d)/q) := by
    have H := sum_le_sum (s := D) fun v hv ↦ incidence (F := F) B hb v (ne_of_mem_erase hv)
    simpa only [Nat.cast_mul, sum_const, nsmul_eq_mul, hD] using H
  have hw : (∑ v ∈ D, ∑ y, w v y) ≤ N^2*μ*(1-μ)/(q*(μ-τ)^2) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun v _ _ ↦
      sum_nonneg fun y _ ↦ by dsimp [w]; split <;> norm_num)).trans (poor A τ ht)
  let b y := ((bad (F := F) A B τ y).card : ℝ)
  have hu : ∑ y, b y ≤ (∑ v ∈ D, ∑ y, w v y) + ∑ v ∈ D, ∑ y, c v y := by
    rw [← sum_add_distrib]; simp_rw [← sum_add_distrib]; rw [sum_comm]
    apply sum_le_sum; intro y _
    simp only [b, bad, card_filter, Nat.cast_sum]; apply sum_le_sum; intro v _
    by_cases h₁ : cnt (F := F) A y v ≤ τ*q <;> by_cases h₂ : y ∈ B (line F y v) <;>
      (dsimp [q] at h₁; norm_num [w, c, q, h₁, h₂])
  let T := univ.filter (fun y ↦ θ*(N-1) ≤ b y)
  have ht' : T.card * (θ*(N-1)) ≤ ∑ y, b y := calc
    _ = ∑ _y ∈ T, θ*(N-1) := by simp
    _ ≤ ∑ y ∈ T, b y := sum_le_sum fun y hy ↦ (mem_filter.mp hy).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have HH := ht'.trans (hu.trans (add_le_add hw hc))
  change (T.card : ℝ)/N ≤ _
  apply (le_div_iff₀ hθ).mpr
  have hpos : 0 < N*(N-1) := by positivity
  apply le_of_mul_le_mul_left (a := N*(N-1)) _ hpos
  convert HH using 1 <;> field_simp

/-- **Multiplicity of a genuine line through the anchor.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. For nonzero $v$, exactly
$q-1$ nonzero directions at $y$ give the same point set as $v$. Thus uniform nonzero directions
give uniform geometric lines, not a distribution favoring particular lines.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, pp. 257–258; the book switches between line parametrizations; the common
finite multiplicity is verified here. -/
theorem multiplicity (y v : V) (hv : v ≠ 0) :
    #{u : V | u ≠ 0 ∧ line F y u = line F y v} = Fintype.card F - 1 := by
  classical
  let T := (univ : Finset F).erase 0
  have inj : Function.Injective (fun t : F ↦ t • v) := fun t s h ↦
    inject_point (F := F) 0 hv (show point 0 v t = point 0 v s by simp [point, h])
  have eqn : (univ.filter fun u : V ↦ u ≠ 0 ∧ line F y u = line F y v) =
      T.image (fun t ↦ t • v) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hu,he⟩
      have hmem : point y u (1:F) ∈ line F y v := he ▸ mem_image_of_mem _ (mem_univ _)
      obtain ⟨t,_,ht⟩ := mem_image.mp hmem
      have ht' : t • v = u := by simpa [point] using ht
      exact ⟨t, mem_erase.mpr ⟨fun h ↦ hu (by simpa [h] using ht'.symm), mem_univ _⟩, ht'⟩
    · rintro ⟨t,ht,rfl⟩; have ht' := ne_of_mem_erase ht
      refine ⟨fun h ↦ ht' (inj (by simpa using h)), ?_⟩
      ext x; simp only [line, mem_image, mem_univ, true_and]; constructor
      · rintro ⟨s,rfl⟩; exact ⟨s*t, by simp [point, mul_smul]⟩
      · rintro ⟨s,rfl⟩; exact ⟨s/t, by simp [point, smul_smul, ht']⟩
  rw [eqn, card_image_of_injective _ inj]; simp [T]

/-- **A passing direction gives the two decoder conditions.**
Let $V$ be a finite vector space over a finite field $F$ of size $q$. Let $A$ be the actual
agreement set of $g,p$. In a fixed affine chart $e$ of the geometric line, let $P$ represent the
target and let $R$ contain every other degree-$d$ polynomial with agreement above $\tau$. For a
nonzero passing direction, line agreement exceeds $\tau$; at the anchor no qualifying rival
matches the target. The chart coordinate $u$ identifies the anchor, and only the target's value
there is needed. This implication does not compute the list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.6.3, Claim 7.59, pp. 257–258; here list completeness at the chosen threshold is a hypothesis,
not the RS list-decoding theorem. -/
theorem passing [DecidableEq F] (g p : V → F) (e : Finset V → F → V) (P : Finset V → F[X])
    (R : Finset V → Finset F[X]) (a v : V) (hv : v ≠ 0) (u : F) (d : ℕ) (τ : ℝ) :
    let A := univ.filter fun x ↦ g x = p x
    let S := line F a v
    let B := fun T ↦ collisions (e T) (P T) (R T)
    let qualifies := fun r : F[X] ↦ r.natDegree ≤ d ∧
      τ * Fintype.card F < (#{t : F | r.eval t = g (e S t)} : ℝ)
    (∀ r, qualifies r → r ≠ P S → r ∈ R S) → e S u = a → (P S).eval u = p a →
      v ∉ bad (F := F) A B τ a → τ * Fintype.card F < cnt (F := F) A a v ∧
        ∀ r, qualifies r → r.eval u = p a → r = P S := by
  classical
  intro A S B qualifies hc hu hp hn
  have H : ¬(cnt (F := F) A a v ≤ τ * Fintype.card F ∨ a ∈ B S) := fun h ↦
    hn (mem_filter.mpr ⟨mem_erase.mpr ⟨hv, mem_univ _⟩, h⟩)
  refine ⟨lt_of_not_ge (fun h ↦ H (Or.inl h)), ?_⟩
  intro r hq he; by_contra hr
  apply H; right
  simp only [B, collisions, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨r,hc _ hq hr,u,he.trans hp.symm,hu⟩

end MathlibExt.Combinatorics.Coding.AnchoredLineIsolation
