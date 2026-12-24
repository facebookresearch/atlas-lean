/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Projective permutations as fingerprints on triples and quadruples

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.2, Proposition 3.24, p. 65; §3.5.5, Definition 3.31 and Proposition 3.33, p. 72. Vadhan
  proves independence for affine and bounded-degree polynomial function families, not for
  projective maps.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line, and
  sections "Order" and "Finite fields", for the classical facts used about projective maps: sharp
  3-transitivity on the projective line, the order of $\mathrm{PGL}(2,q)$, and the isomorphism
  $\mathrm{PGL}(2,3)\cong S_4$.
- Wikipedia, [*Cross-ratio*](https://en.wikipedia.org/wiki/Cross-ratio) (December 2026 version),
  section "Transformational approach", for the cross-ratio as the normalizing projective map and its
  invariance.
-/

open Matrix Equiv Finset OnePoint
open scoped OnePoint

namespace MathlibExt.Probability.ProjectivePermutationFingerprints

variable {F : Type*} [Field F] [DecidableEq F]
local notation "L" => OnePoint F
local notation "G" => GL (Fin 2) F
local notation "T" => Fin 3 ↪ OnePoint F

/-- **Group of actual projective permutations.**
Over a field, use the image of the invertible two-by-two matrices in permutations of the
projective line. Two matrices inducing the same map give just one group element. The added
point is infinity, not a field value serving as a sentinel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, counts affine functions. This projective action includes
non-affine maps. Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
(December 2026 version), opening paragraph, defines the projective linear group as the action
the general linear group induces on projective space. -/
public abbrev group (F : Type*) [Field F] [DecidableEq F] :=
  (MulAction.toPermHom (GL (Fin 2) F) (OnePoint F)).range

/-- **Reference frame.**
Use the three distinct points $(∞,0,1)$ on the projective line over a field, in this order.
An ordered frame is an injection from the three indices, so repetitions are excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, distinguishes fixed distinct inputs. This reference triple sets
the cross-ratio convention used here. -/
@[expose] public def base (F : Type*) [Field F] : Fin 3 ↪ OnePoint F :=
  ⟨![∞, (0 : F), (1 : F)], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private def images (p : T) (g : group F) : T := p.trans g.val.toEmbedding

private theorem fixes (g : G) (h : ∀ j, g • base F j = base F j) (t : L) : g • t = t := by
  have hc : g 1 0 = 0 := smul_infty_eq_self_iff.mp (h 0)
  have hd : g 1 1 ≠ 0 := by intro hh; exact g.det_ne_zero (by simp [Matrix.det_fin_two, hc, hh])
  have hzero : g • ((0 : F) : L) = (0 : F) := h 1
  have hone : g • ((1 : F) : L) = (1 : F) := h 2
  have hb : g 0 1 = 0 := by simpa [smul_some_eq_ite, hc, hd, div_eq_iff hd] using hzero
  have had : g 0 0 = g 1 1 := by simpa [smul_some_eq_ite, hc, hd, hb, div_eq_iff hd] using hone
  cases t using OnePoint.rec with
  | infty => exact h 0
  | coe x => simp [smul_some_eq_ite, hc, hd, hb, had, mul_comm]

private noncomputable def pole (x : L) : G := x.elim 1 fun u ↦
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![u, 1; 1, 0] (by simp [Matrix.det_fin_two])

private theorem pole_infty (x : L) : pole x • (∞ : L) = x := by
  cases x using OnePoint.rec with
  | infty => simp [pole]
  | coe x => rw [smul_infty_eq_ite]; change (if (1 : F) = 0 then ∞ else ((x / 1 : F) : L)) = _; simp

private theorem realize (p : T) : ∃ g : G, ∀ i, g • base F i = p i := by
  let m := pole (p 0)
  have h0 : m • (∞ : L) = p 0 := pole_infty _
  have finite (i : Fin 3) (hi : i ≠ 0) : ∃ z : F, (z : L) = m⁻¹ • p i := by
    apply ne_infty_iff_exists.mp; intro eqn; have he := congrArg (m • ·) eqn
    exact hi (p.injective (by simpa [h0] using he))
  obtain ⟨b, hb⟩ := finite 1 (by decide); obtain ⟨c, hc⟩ := finite 2 (by decide)
  have hn : c ≠ b := by
    intro he; have eqn := hc.symm.trans ((congrArg (fun z : F ↦ (z : L)) he).trans hb)
    exact (by decide : (2 : Fin 3) ≠ 1) (p.injective (MulAction.injective _ eqn))
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero !![c - b, b; 0, 1]
    (by simpa [Matrix.det_fin_two] using sub_ne_zero.mpr hn)
  have ha (z : F) : a • (z : L) = (((c - b) * z + b : F) : L) := by
    rw [smul_some_eq_ite]; change (if 0 * z + 1 = 0 then ∞ else _ ) = _; simp [a]
  refine ⟨m * a, ?_⟩; intro i; rw [mul_smul]; fin_cases i
  · change m • (a • (∞ : L)) = _; rw [smul_infty_eq_self_iff.mpr (show a 1 0 = 0 from rfl), h0]; rfl
  · change m • (a • ((0 : F) : L)) = _; simp [ha, hb]
  · change m • (a • ((1 : F) : L)) = _; simp [ha, hc]

private noncomputable def frameEquiv : group F ≃ T := Equiv.ofBijective (images (base F)) (by
  constructor
  · intro g h he; apply Subtype.ext; apply Equiv.ext; intro t
    obtain ⟨A, hA⟩ := g.property; obtain ⟨B, hB⟩ := h.property
    have H (j) : A • base F j = B • base F j := by
      change (MulAction.toPermHom G L A) _ = (MulAction.toPermHom G L B) _
      rw [hA, hB]; exact congrArg (fun e : T ↦ e j) he
    have fix := fixes (B⁻¹ * A) (fun j ↦ by rw [mul_smul, H, inv_smul_smul]) t
    change g.val t = h.val t
    rw [← hA, ← hB]; change A • t = B • t
    simpa [mul_smul] using congrArg (B • ·) fix
  · intro p; obtain ⟨g, hg⟩ := realize p
    exact ⟨⟨MulAction.toPermHom G L g, g, rfl⟩, Function.Embedding.ext hg⟩)

/-- **Sharp transitivity on ordered distinct triples.**
Over any field the map sending a projective permutation to the images of a fixed frame
is a bijection onto all frames. Its inverse selects a unique permutation, not a unique
matrix representative.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.5, Proposition 3.33, p. 72, counts interpolating polynomials.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line:
  sharp 3-transitivity on the projective line. -/
public noncomputable def evaluation (p : T) : group F ≃ T :=
  (Equiv.mulRight (frameEquiv.symm p)).trans frameEquiv

/-- **The interpolation equivalence really evaluates the three inputs.**
For a field, an ordered frame $p$ and a projective permutation $g$, its frame under
the equivalence has $i$th entry $g(p_i)$ for each of the three indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, prescribes two affine values. Here the frame interpolation map
tracks three projective values. -/
public theorem evaluation_apply (p : T) (g : group F) (i : Fin 3) :
    evaluation p g i = g.val (p i) := by
  have h := congrArg (fun e : T ↦ e i) (frameEquiv.apply_symm_apply p)
  change g.val ((frameEquiv.symm p).val (base F i)) = _; rw [← h]; rfl

/-- **Cross-ratio with the $∞,0,1$ normalization.**
For three different projective points $p$ and any fourth point $x$, apply the unique
projectivity taking $p$ to $(∞,0,1)$. The output may itself be infinite; this convention
also assigns meaningful coordinates if $x$ equals one of the three points.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.5, Definition 3.31, p. 72, describes fixed-key distributions, not this cross-ratio.
- Wikipedia, [*Cross-ratio*](https://en.wikipedia.org/wiki/Cross-ratio) (December 2026 version),
  section "Transformational approach": the cross-ratio as the image under the projectivity sending
  three distinct points to fixed reference points. -/
public noncomputable def cross (p : T) (x : L) : L := (frameEquiv.symm p).val.symm x

/-- **The fourth output is forced by cross-ratio.**
For frames $p,q$ over a field and fourth input and target $x,y$ on its projective line,
the unique interpolant also sends $x$ to $y$ exactly when the two normalized ratios agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, supplies no four-point claim for projective permutations. This
orbit constraint follows from their three-point rigidity. -/
public theorem fourth (p q : T) (x y : L) :
    ((evaluation p).symm q).val x = y ↔ cross p x = cross q y := by
  change (frameEquiv.symm q).val ((frameEquiv.symm p).val.symm x) = y ↔ _
  exact (frameEquiv.symm q).val.eq_symm_apply.symm

/-- **Computing a cross-ratio by a normalizing matrix.**
If an invertible two-by-two field matrix carries the ordered frame $p$ to $(∞,0,1)$, its
action on any additional projective point computes the cross-ratio. The formula uses the
projective action, so the point may be a pole or infinity.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.2, Proposition 3.24, p. 65, uses affine maps.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line: the
  fractional-linear map sending three points to $0,1,\infty$, identified with the cross-ratio. -/
public theorem normalized (p : T) (m : G) (hm : ∀ i, m • p i = base F i) (x : L) :
    cross p x = m • x := by
  let g : group F := ⟨MulAction.toPermHom G L m, m, rfl⟩
  have he : g * frameEquiv.symm p = 1 := by
    apply (frameEquiv (F := F)).injective; ext i
    have h := congrArg (fun e : T ↦ e i) (frameEquiv.apply_symm_apply p)
    change m • ((frameEquiv.symm p).val (base F i)) = base F i
    change (frameEquiv.symm p).val (base F i) = p i at h; rw [h, hm]
  have hg : g = (frameEquiv.symm p)⁻¹ := eq_inv_of_mul_eq_one_left he
  change (frameEquiv.symm p)⁻¹.val x = g.val x; rw [hg]

/-- **Ordinary cross-ratio in finite coordinates.**
If the first three points are distinct finite values $a,b,c$ in the field $F$, the cross-ratio at
finite $t≠a$ is $(t-b)(c-a)/((t-a)(c-b))$. Thus normalization by a projective frame computes the
usual ratio, without performing division at a pole or at infinity.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.5, Definition 3.31, p. 72, describes joint function outputs.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line: the
  explicit fractional-linear formula of the cross-ratio. -/
public theorem cross_finite (p : T) {a b c t : F} (h₀ : p 0 = ↑a) (h₁ : p 1 = ↑b)
    (h₂ : p 2 = ↑c) (ht : t ≠ a) :
    cross p (↑t) = (((t - b) * (c - a) / ((t - a) * (c - b)) : F) : L) := by
  have ne {i j : Fin 3} (h : i ≠ j) := p.injective.ne h
  have ba : b ≠ a := by simpa [h₁, h₀] using ne (by decide : (1 : Fin 3) ≠ 0)
  have ca : c ≠ a := by simpa [h₂, h₀] using ne (by decide : (2 : Fin 3) ≠ 0)
  have cb : c ≠ b := by simpa [h₂, h₁] using ne (by decide : (2 : Fin 3) ≠ 1)
  let A : Matrix (Fin 2) (Fin 2) F := !![c - a, -(c - a) * b; c - b, -(c - b) * a]
  have det : A.det ≠ 0 := by
    have hd : A.det = (c - a) * (c - b) * (b - a) := by simp [A, det_fin_two]; ring
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ca) (sub_ne_zero.mpr cb)) (sub_ne_zero.mpr ba)
  let m := Matrix.GeneralLinearGroup.mkOfDetNeZero A det
  have act (z : F) : m • (z : L) = if (c - b) * (z - a) = 0 then ∞ else
      (((c - a) * (z - b) / ((c - b) * (z - a)) : F) : L) := by
    rw [smul_some_eq_ite]
    change (if (c - b) * z + -(c - b) * a = 0 then ∞ else
      ((((c - a) * z + -(c - a) * b) / ((c - b) * z + -(c - b) * a) : F) : L)) = _
    simp only [neg_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [normalized p m _ (↑t), act,
    ite_eq_right (mul_ne_zero (sub_ne_zero.mpr cb) (sub_ne_zero.mpr ht))]
  · congr 1; ring
  · intro i; fin_cases i
    · change m • p 0 = ∞; simp [h₀, act]
    · change m • p 1 = ((0 : F) : L); simp [h₁, act, sub_ne_zero.mpr cb, sub_ne_zero.mpr ba]
    · change m • p 2 = ((1 : F) : L)
      simp [h₂, act, sub_ne_zero.mpr cb, sub_ne_zero.mpr ca, mul_comm]

variable [Fintype F]

open scoped Classical in
/-- **Uniform projectivities have the without-replacement triple law.**
In a field of order $q$, sample uniformly from the actual projective permutations. There
are $(q+1)q(q-1)$ of them. Given three distinct inputs and *any* ordered target values,
exactly one map realizes a distinct triple and none realizes a triple with repetitions.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.5, Definition 3.31 and Proposition 3.33, p. 72, give uniform values with replacement for
  polynomial functions.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line, and
  section "Order": sharp 3-transitivity and the order of $\mathrm{PGL}(2,q)$. -/
public theorem triple_law (p : T) (t : Fin 3 → L) :
    let q := Fintype.card F
    let C := (univ.filter fun g : group F ↦ ∀ i, g.val (p i) = t i).card
    Fintype.card (group F) = (q + 1) * q * (q - 1) ∧ C = (if Function.Injective t then 1 else 0) ∧
      (C : ℚ) / Fintype.card (group F) = if Function.Injective t then
        1 / (((q + 1) * q * (q - 1) : ℕ) : ℚ) else 0 := by
  classical
  intro q C
  have hL : Fintype.card L = q + 1 :=
    (Fintype.card_congr (Equiv.refl (Option F))).trans Fintype.card_option
  have card : Fintype.card (group F) = (q + 1) * q * (q - 1) := by
    rw [Fintype.card_congr (evaluation p), Fintype.card_embedding_eq, Fintype.card_fin, hL]
    simp [Nat.descFactorial_succ]; ring
  have hc : C = if Function.Injective t then 1 else 0 := by
    by_cases h : Function.Injective t
    · let Q : T := ⟨t, h⟩; rw [ite_eq_left h]; apply card_eq_one.mpr
      refine ⟨(evaluation p).symm Q, ?_⟩; ext g
      simp only [mem_filter, mem_univ, true_and, mem_singleton, (evaluation p).eq_symm_apply]
      constructor
      · intro hg; ext i; exact (evaluation_apply ..).trans (hg i)
      · intro he i; exact (evaluation_apply ..).symm.trans (congrArg (fun f : T ↦ f i) he)
    · rw [ite_eq_right h]; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro g _ hg
      exact h ((funext hg) ▸ g.val.injective.comp p.injective)
  exact ⟨card, hc, by rw [card, hc]; split_ifs <;> simp⟩

open scoped Classical in
/-- **Exact mass of an ordered quadruple.**
In a finite field with $n$ elements, fix three distinct inputs with three distinct specified
targets, and add a fourth input and target, either finite or infinite. The number of
projective permutations meeting all four prescriptions is one when the normalized
cross-ratios of the fourth input (against the input frame) and of the fourth target (against
the target frame) agree, and zero otherwise; so the quadruple has probability
$1/((n+1)n(n-1))$ or zero. The fourth input may repeat an input.

Sources:
- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
  §3.5.5, Proposition 3.33, p. 72, supplies fixed-coordinate independence for polynomial
  functions.
- Wikipedia, [*Projective linear group*](https://en.wikipedia.org/wiki/Projective_linear_group)
  (December 2026 version), the list on the action of $\mathrm{PGL}(2,K)$ on the projective line: a
  projectivity is fixed by three points, and the cross-ratio decides where a fourth point goes. -/
public theorem quadruple_law (p q : T) (x y : L) :
    let C := (univ.filter fun g : group F ↦ (∀ i, g.val (p i) = q i) ∧ g.val x = y).card
    let n := Fintype.card F
    C = (if cross p x = cross q y then 1 else 0) ∧ (C : ℚ) / Fintype.card (group F) =
      if cross p x = cross q y then 1 / (((n + 1) * n * (n - 1) : ℕ) : ℚ) else 0 := by
  classical
  intro C n; have ht := triple_law p q
  have hh (g : group F) : ((∀ i, g.val (p i) = q i) ∧ g.val x = y) ↔
      (∀ i, g.val (p i) = q i) ∧ cross p x = cross q y := by
    by_cases ok : ∀ i, g.val (p i) = q i
    · have eqn : evaluation p g = q :=
        Function.Embedding.ext fun i ↦ (evaluation_apply ..).trans (ok i)
      have hg := (evaluation p).eq_symm_apply.mpr eqn
      simp only [hg, fourth]
    · simp [ok]
  have hc : C = if cross p x = cross q y then 1 else 0 := by
    dsimp only [C]; simp_rw [hh]; split_ifs with h
    · simpa only [h, and_true, q.injective, ite_true] using ht.2.1
    · simp [h]
  exact ⟨hc, by rw [hc, ht.1]; split_ifs <;> simp [n]⟩

end MathlibExt.Probability.ProjectivePermutationFingerprints
