/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete Meixner ensemble for geometric last-passage percolation

The source locator is taken from the roadmap article; the paper was not consulted here.
The proof uses local matrix RSK growth rules, encoding a semistandard tableau by the chain of
shapes of its subtableaux on the first $k$ letters. The two boundary chains have the same final
shape. Their counts are binomial determinants; evaluating these gives the squared Vandermonde.

The squared differences are formed in the reals, so tuples in any coordinate order have the same
weight. In particular, the sum defining the normalizer is over all tuples, not just decreasing ones.
-/

@[expose] public section

namespace ProbabilityTheory.GeometricLastPassage

/-- **Meixner weight.** For $h\in\mathbb N^N$, $\alpha=M-N$ and $0<q<1$, the unnormalized weight is
$W(h)=\prod_{i<j}(h_i-h_j)^2\prod_i\binom{h_i+\alpha}{h_i}q^{h_i}$.

Source: [K. Johansson, *Shape fluctuations and random matrices*
(§1, Proposition 1.3, (1.13))][johansson2000shape] (not read; unverified). -/
noncomputable def weight (M N : ℕ) (q : ℝ) (h : Fin N → ℕ) : ℝ :=
  (∏ i, ∏ j ∈ Finset.Ioi i, ((h i : ℝ) - h j) ^ 2) *
    ∏ i, (((h i + (M - N)).choose (h i) : ℕ) : ℝ) * q ^ h i

/-- **Meixner normalizer.** The partition function is $Z_{M,N,q}=\sum_{h\in\mathbb N^N}W(h)$,
with no ordering constraint on the coordinates.

Source: [K. Johansson, *Shape fluctuations and random matrices*
(§1, Proposition 1.3, (1.13))][johansson2000shape] (not read; unverified). -/
noncomputable def normalizer (M N : ℕ) (q : ℝ) : ℝ := ∑' h, weight M N q h

private theorem weight_nonneg (M N : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : Fin N → ℕ) :
    0 ≤ weight M N q h := by
  delta weight
  positivity

private theorem summable_product {f : ℕ → ℝ} (hf : Summable f) (hf₀ : 0 ≤ f) (N : ℕ) :
    Summable (fun h : Fin N → ℕ => ∏ i, f (h i)) := by
  induction N with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    apply (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff.mp
    have hprod := hf.mul_of_nonneg ih hf₀ (fun h => Finset.prod_nonneg fun i _ => hf₀ (h i))
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply] using hprod

private theorem shifted_summable {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ d * q ^ n) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq'
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ d * q ^ n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one d hnorm)
  simpa only [Nat.cast_add_one, pow_succ q, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
    using hs.mul_right q⁻¹

private theorem vandermonde_bound {N : ℕ} (h : Fin N → ℕ) :
    (∏ i, ∏ j ∈ Finset.Ioi i, ((h i : ℝ) - h j) ^ 2) ≤
      (∏ i, ((h i : ℝ) + 1)) ^ (2 * N * N) := by
  let A := ∏ i, ((h i : ℝ) + 1)
  have hone : 1 ≤ A := Finset.one_le_prod₀ fun i _ => by simp
  have hle (i : Fin N) : (h i : ℝ) ≤ A := by
    have hi := Finset.le_prod_max_one (Finset.mem_univ i) (fun j => (h j : ℝ) + 1)
    simpa [A, max_eq_left] using
      (le_add_of_nonneg_right (a := (h i : ℝ)) zero_le_one).trans hi
  have hrow (i : Fin N) : (∏ j ∈ Finset.Ioi i, ((h i : ℝ) - h j) ^ 2) ≤ (A ^ 2) ^ N := by
    calc
      _ ≤ ∏ _j ∈ Finset.Ioi i, A ^ 2 := by
        apply Finset.prod_le_prod₀ (fun j _ => sq_nonneg _)
        intro j _
        exact sq_le_sq' (by linarith [hle j, Nat.cast_nonneg (α := ℝ) (h i)])
          (by linarith [hle i, Nat.cast_nonneg (α := ℝ) (h j)])
      _ ≤ (A ^ 2) ^ N := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ (one_le_pow₀ hone) (by simpa using (Finset.Ioi i).card_le_univ)
  calc
    _ ≤ ∏ _i : Fin N, (A ^ 2) ^ N :=
      Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hrow i)
    _ = _ := by simp [A, pow_mul]

private theorem weight_bound (M N : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : Fin N → ℕ) :
    weight M N q h ≤ ∏ i, ((h i : ℝ) + 1) ^ (2 * N * N + (M - N)) * q ^ h i := by
  let a := M - N
  have hc (i : Fin N) : (((h i + a).choose (h i) : ℕ) : ℝ) ≤ ((h i : ℝ) + 1) ^ a := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.choose_add_le_add_one_pow (h i) a
  have hw := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Nat.cast_nonneg (α := ℝ) _)
    (fun i _ => hc i)
  delta weight
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  conv_rhs => simp only [pow_add, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [Finset.prod_pow] at hw
  exact mul_le_mul (vandermonde_bound h) hw (by positivity) (by positivity)

/-- **Existence of the Meixner normalizer.** For $0<q<1$, the weight $W$ on $\mathbb N^N$ is
summable and $Z_{M,N,q}>0$. A tuple with distinct coordinates gives a strictly positive summand.

Source: [K. Johansson, *Shape fluctuations and random matrices*
(§1, Proposition 1.3, (1.13))][johansson2000shape] (not read; unverified). -/
private theorem summable_weight_and_normalizer_pos (M N : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (weight M N q) ∧ 0 < normalizer M N q := by
  let d := 2 * N * N + (M - N)
  have hs := summable_product (shifted_summable hq hq' d) (fun n => by dsimp; positivity) N
  have hw := hs.of_nonneg_of_le (weight_nonneg M N hq.le) (weight_bound M N hq.le)
  refine ⟨hw, hw.tsum_pos (weight_nonneg M N hq.le) Fin.val ?_⟩
  delta weight
  apply mul_pos
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    apply sq_pos_of_ne_zero
    apply sub_ne_zero.mpr
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact_mod_cast (Fin.mk_lt_mk.mp hij).ne
  · refine Finset.prod_pos fun i _ => mul_pos ?_ (pow_pos hq _)
    exact_mod_cast Nat.choose_pos (Nat.le_add_right i.val (M - N))

/-- **Restricted Meixner mass.** Set $S_{M,N,q}(t)=\sum_h W(h)$ over those $h\in\mathbb N^N$
for which $h_i\le t+N-1$ for every $i$.

Source: [K. Johansson, *Shape fluctuations and random matrices*
(§1, Proposition 1.3, (1.13))][johansson2000shape] (not read; unverified). -/
noncomputable def restrictedMass (M N : ℕ) (q t : ℝ) : ℝ :=
  ∑' h : Fin N → ℕ, if ∀ i, (h i : ℝ) ≤ t + N - 1 then weight M N q h else 0

private def passageAux : (M N : ℕ) → (Fin M → Fin N → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | m + 1, n + 1, w => w (Fin.last m) (Fin.last n) +
      max (passageAux m (n + 1) (fun i j => w i.castSucc j))
        (passageAux (m + 1) n (fun i j => w i j.castSucc))

/-- **Up-right lattice path.** A path to $(m,n)$ starts at $(0,0)$ and increases one coordinate
by one at each step. Thus it visits precisely $m+n+1$ vertices, including the endpoints.

Source: [K. Johansson, *Shape fluctuations and random matrices* (§1, (1.1))][johansson2000shape]
(not read; unverified). -/
inductive GridPath : ℕ → ℕ → Type
  /-- **Starting path.** The path consisting only of the vertex $(0,0)$. -/
  | start : GridPath 0 0
  /-- **First-coordinate step.** Append the vertex $(i+1,j)$ after $(i,j)$. -/
  | down {i j : ℕ} : GridPath i j → GridPath (i + 1) j
  /-- **Second-coordinate step.** Append the vertex $(i,j+1)$ after $(i,j)$. -/
  | right {i j : ℕ} : GridPath i j → GridPath i (j + 1)

/-- **Weight of a path.** For weights on an $(m+1)\times(n+1)$ rectangle and an up-right path
$\pi$ from $(0,0)$ to $(m,n)$, its weight is $\sum_{(i,j)\in\pi}w_{i,j}$. The one-vertex path
contributes $w_{0,0}$; each subsequent step adds the weight of its new endpoint.

Source: [K. Johansson, *Shape fluctuations and random matrices* (§1, (1.1))][johansson2000shape]
(not read; unverified). -/
def pathWeight {m n : ℕ} (p : GridPath m n) (w : Fin (m + 1) → Fin (n + 1) → ℕ) : ℕ :=
  match p with
  | .start => w 0 0
  | @GridPath.down i j p => w (Fin.last (i + 1)) (Fin.last j) + pathWeight p (fun k => w k.castSucc)
  | @GridPath.right i j p =>
      w (Fin.last i) (Fin.last (j + 1)) + pathWeight p (fun k l => w k l.castSucc)

private theorem weight_down {i j : ℕ} (p : GridPath i j) (w : Fin (i + 2) → Fin (j + 1) → ℕ) :
    pathWeight (.down p) w = w (Fin.last (i + 1)) (Fin.last j) +
      pathWeight p (fun k => w k.castSucc) := rfl

private theorem weight_right {i j : ℕ} (p : GridPath i j) (w : Fin (i + 1) → Fin (j + 2) → ℕ) :
    pathWeight (.right p) w = w (Fin.last i) (Fin.last (j + 1)) +
      pathWeight p (fun k l => w k l.castSucc) := rfl

private theorem pathWeight_le {m n : ℕ} (p : GridPath m n) (w : Fin (m + 1) → Fin (n + 1) → ℕ) :
    pathWeight p w ≤ passageAux (m + 1) (n + 1) w := by
  induction p with
  | start => change w 0 0 ≤ _; simp [passageAux]
  | down p ih =>
    rw [weight_down, passageAux]
    exact Nat.add_le_add_left ((ih _).trans (le_max_left _ _)) _
  | right p ih =>
    rw [weight_right, passageAux]
    exact Nat.add_le_add_left ((ih _).trans (le_max_right _ _)) _

private theorem attained : ∀ (m n : ℕ) (w : Fin (m + 1) → Fin (n + 1) → ℕ),
    ∃ p : GridPath m n, pathWeight p w = passageAux (m + 1) (n + 1) w
  | 0, 0, w => ⟨.start, by change w 0 0 = _; simp [passageAux]⟩
  | m + 1, 0, w => by
    obtain ⟨p, he⟩ := attained m 0 (fun i => w i.castSucc)
    have hz (u : Fin (m + 2) → Fin 0 → ℕ) : passageAux (m + 2) 0 u = 0 := by rw [passageAux]
    exact ⟨.down p, by rw [weight_down, passageAux, he, hz, Nat.max_zero]⟩
  | 0, n + 1, w => by
    obtain ⟨p, he⟩ := attained 0 n (fun i j => w i j.castSucc)
    have hz (u : Fin 0 → Fin (n + 2) → ℕ) : passageAux 0 (n + 2) u = 0 := by rw [passageAux]
    exact ⟨.right p, by rw [weight_right, passageAux, he, hz, Nat.zero_max]⟩
  | m + 1, n + 1, w => by
    obtain ⟨p, hp⟩ := attained m (n + 1) (fun i => w i.castSucc)
    obtain ⟨r, hr⟩ := attained (m + 1) n (fun i j => w i j.castSucc)
    rw [passageAux]
    rcases le_total (pathWeight p _) (pathWeight r _) with h | h
    · exact ⟨.right r, by rw [weight_right, ← hp, ← hr, max_eq_right h]⟩
    · exact ⟨.down p, by rw [weight_down, ← hp, ← hr, max_eq_left h]⟩

/-- **Last-passage time on a rectangle.** For an array of nonnegative integer weights,
$G_{M,N}(w)=\max_{\pi}\sum_{(i,j)\in\pi}w_{i,j}$, where the paths run from $(1,1)$ to $(M,N)$
by increasing exactly one coordinate by one at each step. Both endpoints contribute. For an
empty rectangle set $G_{M,N}=0$. The supremum in the definition is attained on nonempty grids.

Source: [K. Johansson, *Shape fluctuations and random matrices* (§1, (1.1))][johansson2000shape]
(not read; unverified). -/
noncomputable def passage : (M N : ℕ) → (Fin M → Fin N → ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | m + 1, n + 1, w => sSup (Set.range (fun p : GridPath m n => pathWeight p w))

private theorem path_eq_aux : ∀ (M N : ℕ) (w : Fin M → Fin N → ℕ), passage M N w = passageAux M N w
  | 0, _, _ => by change 0 = _; rw [passageAux]
  | _ + 1, 0, _ => by change 0 = _; rw [passageAux]
  | m + 1, n + 1, w => by
    apply IsGreatest.csSup_eq
    exact ⟨attained m n w, fun _ ⟨p, he⟩ => he ▸ pathWeight_le p w⟩

namespace Growth

open MeasureTheory ProbabilityTheory Finset Matrix

/-! ### Reversible growth on a matrix

Shapes are padded row lengths. A horizontal strip interlaces its two shapes. The local growth
rule bijects the missing southwest corner and its weight with the northeast corner. Chains and
rows are stored in reverse order, so removing the last strip is a list-head operation. -/

private abbrev Shape := ℕ → ℕ
private def between (a b : Shape) := ∀ i, b (i + 1) ≤ a i ∧ a i ≤ b i
private def put (a b c : Shape) (x : ℕ) : Shape
  | 0 => max (b 0) (c 0) + x
  | i + 1 => max (b (i + 1)) (c (i + 1)) + (min (b i) (c i) - a i)
private def take (b c d : Shape) : Shape :=
  fun i => min (b i) (c i) - (d (i + 1) - max (b (i + 1)) (c (i + 1)))
private def entry (b c d : Shape) := d 0 - max (b 0) (c 0)

private theorem put_valid {a b c : Shape} (hb : between a b) (hc : between a c) (x : ℕ) :
    between b (put a b c x) ∧ between c (put a b c x) := by
  constructor <;> intro i <;> constructor
  all_goals have hab := hb i
  all_goals have hac := hc i
  all_goals cases i <;> simp only [put] <;> omega

private theorem take_valid {b c d : Shape} (hb : between b d) (hc : between c d) :
    between (take b c d) b ∧ between (take b c d) c := by
  constructor <;> intro i
  all_goals have hb₀ := hb i
  all_goals have hc₀ := hc i
  all_goals have hb₁ := hb (i + 1)
  all_goals have hc₁ := hc (i + 1)
  all_goals dsimp [take]; omega

private theorem take_put {a b c : Shape} (hb : between a b) (hc : between a c) (x : ℕ) :
    take b c (put a b c x) = a := by
  funext i
  have hab := hb i
  have hac := hc i
  simp only [take, put]
  omega

private theorem entry_put (a b c : Shape) (x : ℕ) : entry b c (put a b c x) = x := by
  simp [entry, put]

private theorem put_take {b c d : Shape} (hb : between b d) (hc : between c d) :
    put (take b c d) b c (entry b c d) = d := by
  funext i
  cases i with
  | zero =>
    have hab := hb 0
    have hac := hc 0
    simp only [put, entry]
    omega
  | succ i =>
    have hb₀ := hb i
    have hc₀ := hc i
    have hb₁ := hb (i + 1)
    have hc₁ := hc (i + 1)
    simp only [put, take]
    omega

private def tip (p : List Shape) : Shape := p.headD 0
private def valid : List Shape → Prop
  | [] => True
  | a :: p => valid p ∧ between (tip p) a

private def insertRow : List Shape → List ℕ → List Shape
  | b :: p, x :: xs =>
    let c := insertRow p xs
    put (tip p) b (tip c) x :: c
  | _, _ => []
private def removeRow (b : Shape) : List Shape → List Shape × List ℕ
  | [] => ([], [])
  | d :: c =>
    let r := removeRow (take b (tip c) d) c
    (b :: r.1, entry b (tip c) d :: r.2)

private theorem insert_spec (p : List Shape) (x : List ℕ) (hp : valid p)
    (hx : x.length = p.length) :
    valid (insertRow p x) ∧ between (tip p) (tip (insertRow p x)) ∧
      removeRow (tip p) (insertRow p x) = (p, x) ∧ (insertRow p x).length = p.length := by
  induction p generalizing x with
  | nil =>
    have he : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    simp [valid, tip, insertRow, between, removeRow]
  | cons b p ih =>
    obtain ⟨hp', hb⟩ := hp
    cases x with
    | nil => simp at hx
    | cons x xs =>
      obtain ⟨hc, hbc, hinv, hlen⟩ := ih xs hp' (by simpa using hx)
      obtain ⟨hbd, hcd⟩ := put_valid hb hbc x
      simp only [insertRow, valid, tip, List.headD_cons, removeRow, List.length_cons] at *
      refine ⟨⟨hc, hcd⟩, hbd, ?_, by omega⟩
      rw [take_put hb hbc, entry_put, hinv]

private theorem remove_spec (d : List Shape) (b : Shape) (hd : valid d) (hb : between b (tip d)) :
    valid (removeRow b d).1 ∧ tip (removeRow b d).1 = b ∧
      (removeRow b d).1.length = d.length ∧ (removeRow b d).2.length = d.length ∧
        insertRow (removeRow b d).1 (removeRow b d).2 = d := by
  induction d generalizing b with
  | nil =>
    have he : b = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero (hb i).2
    subst b
    simp [valid, removeRow, insertRow, tip]
  | cons d c ih =>
    obtain ⟨hc, hcd⟩ := hd
    obtain ⟨hab, hac⟩ := take_valid hb hcd
    obtain ⟨hp, htip, hpLen, hxLen, hinv⟩ := ih _ hc hac
    simp only [removeRow, valid, tip, List.headD_cons, List.length_cons, insertRow] at *
    rw [htip, hinv, put_take hb hcd]
    exact ⟨⟨hp, hab⟩, trivial, by omega, by omega, rfl⟩

private def encode (n : ℕ) : List (List ℕ) → List Shape × List Shape
  | [] => (List.replicate n 0, [])
  | x :: xs =>
    let r := encode n xs
    let p := insertRow r.1 x
    (p, tip p :: r.2)

private def decode (p : List Shape) : List Shape → List (List ℕ)
  | [] => []
  | _ :: q =>
    let r := removeRow (tip q) p
    r.2 :: decode r.1 q

private theorem tip_replicate (n : ℕ) : tip (List.replicate n 0) = 0 := by
  cases n <;> simp [tip, List.replicate_succ]

private theorem valid_replicate (n : ℕ) : valid (List.replicate n 0) := by
  induction n with
  | zero => trivial
  | succ n ih => simpa only [List.replicate_succ, valid, tip_replicate, ih, true_and] using
      (show between (0 : Shape) 0 by simp [between])

private theorem encode_spec (n : ℕ) (xs : List (List ℕ)) (hrect : ∀ x ∈ xs, x.length = n) :
    let r := encode n xs
    valid r.1 ∧ valid r.2 ∧ tip r.1 = tip r.2 ∧ r.1.length = n ∧ r.2.length = xs.length ∧
      decode r.1 r.2 = xs := by
  induction xs with
  | nil => exact ⟨valid_replicate n, trivial, tip_replicate n, List.length_replicate, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨hP, hQ, he, hplen, hqlen, hdec⟩ := ih (fun y hy => hrect y (by simp [hy]))
    obtain ⟨hnew, hbetween, hinv, hlen⟩ := insert_spec _ x hP ((hrect x (by simp)).trans hplen.symm)
    dsimp only [encode, valid, tip, List.headD_cons, List.length_cons, decode]
    change _ ∧ (_ ∧ between (tip _) _) ∧ _
    refine ⟨hnew, ⟨hQ, he ▸ hbetween⟩, rfl, hlen.trans hplen, by omega, ?_⟩
    change (removeRow (tip _) _).2 :: decode (removeRow (tip _) _).1 _ = x :: xs
    rw [← he, hinv]
    exact congrArg (x :: ·) hdec

private theorem valid_of_tip_zero {p : List Shape} (hp : valid p) (hz : tip p = 0) :
    p = List.replicate p.length 0 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change b = 0 at hz
    subst b
    have ht : tip p = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero (hp.2 i).2
    simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih hp.1 ht

private theorem decode_spec (p q : List Shape) (hp : valid p) (hq : valid q) (he : tip p = tip q) :
    let xs := decode p q
    (∀ x ∈ xs, x.length = p.length) ∧ xs.length = q.length ∧ encode p.length xs = (p, q) := by
  induction q generalizing p with
  | nil =>
    have hz : tip p = 0 := he
    exact ⟨by simp [decode], rfl, Prod.ext (valid_of_tip_zero hp hz).symm rfl⟩
  | cons d q ih =>
    obtain ⟨hq', hbd⟩ := hq
    change tip p = d at he
    subst d
    obtain ⟨hprev, htip, hpLen, hxLen, hinv⟩ := remove_spec p (tip q) hp hbd
    obtain ⟨hrect, hlen, henc⟩ := ih _ hprev hq' htip
    dsimp only [decode, List.length_cons]
    refine ⟨?_, by omega, ?_⟩
    · intro row hrow
      rcases List.mem_cons.mp hrow with hx | hx
      · exact hx ▸ hxLen
      · exact (hrect _ hx).trans hpLen
    · simp only [encode, ← hpLen] at ⊢
      rw [henc, hinv]

private theorem beyond {p : List Shape} (hp : valid p) {k : ℕ} (hk : p.length ≤ k) :
    tip p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons b p ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact Nat.eq_zero_of_le_zero (ih hp.1 (by simpa using hk) ▸ (hp.2 k).1)

private def volume (n : ℕ) (a : Shape) := ∑ k ∈ Finset.range n, a k

private theorem volume_put {a b c : Shape} (hb : between a b) (hc : between a c) (x k : ℕ) :
    volume (k + 1) (put a b c x) + volume k a + min (b k) (c k) =
      volume (k + 1) b + volume (k + 1) c + x := by
  induction k with
  | zero => simp [volume, put]; omega
  | succ k ih =>
    have hba := hb k
    have hca := hc k
    simp only [volume, Finset.sum_range_succ] at ih ⊢
    simp only [put] at *
    omega

private theorem volume_insert (p : List Shape) (v : List ℕ) (hp : valid p)
    (hlen : v.length = p.length) (k : ℕ) (hk : p.length ≤ k) :
    volume (k + 1) (tip (insertRow p v)) = volume (k + 1) (tip p) + v.sum := by
  induction p generalizing v with
  | nil =>
    have he : v = [] := List.length_eq_zero_iff.mp hlen
    simp [he, insertRow]
  | cons b p ih =>
    cases v with
    | nil => simp at hlen
    | cons x v =>
      obtain ⟨hP, hB⟩ := hp
      have hl : v.length = p.length := by simpa using hlen
      have hr := insert_spec p v hP hl
      have hpLen : p.length ≤ k := by simp only [List.length_cons] at hk; omega
      have hrec := ih v hP hl hpLen
      have hvol := volume_put hB hr.2.1 x k
      have hzero := beyond hP hpLen
      have hc := beyond hr.1 (hr.2.2.2.trans_le hpLen)
      have ha : volume (k + 1) (tip p) = volume k (tip p) := by
        simp [volume, Finset.sum_range_succ, hzero]
      change volume (k + 1) (put _ _ _ _) = volume (k + 1) b + _
      simp only [List.sum_cons] at ⊢
      omega

private theorem volume_encode (n : ℕ) (xs : List (List ℕ)) (hrect : ∀ x ∈ xs, x.length = n) :
    volume (n + 1) (tip (encode n xs).1) = (xs.map List.sum).sum := by
  induction xs with
  | nil => simp [encode, tip_replicate, volume]
  | cons x xs ih =>
    have hr : ∀ y ∈ xs, y.length = n := fun y hy => hrect y (by simp [hy])
    have hs := encode_spec n xs hr
    have hvol := volume_insert _ x hs.1 ((hrect x (by simp)).trans hs.2.2.2.1.symm) n hs.2.2.2.1.le
    simpa [encode, ih hr, Nat.add_comm] using hvol

private def revVec {n : ℕ} {α : Type} (f : Fin n → α) := (List.ofFn f).reverse
private theorem revVec_succ {n : ℕ} {α : Type} (f : Fin (n + 1) → α) :
    revVec f = f (Fin.last n) :: revVec (fun i => f i.castSucc) := by
  unfold revVec
  rw [List.ofFn_succ' f, List.concat_eq_append, List.reverse_append]
  rfl

private def rows {m n : ℕ} (w : Fin m → Fin n → ℕ) := revVec (fun i => revVec (w i))
private theorem rows_rect {m n : ℕ} (w : Fin m → Fin n → ℕ) (x : List ℕ) (hx : x ∈ rows w) :
    x.length = n := by
  simp only [rows, revVec, List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  simp

private theorem rows_succ {m n : ℕ} (w : Fin (m + 1) → Fin n → ℕ) :
    rows w = revVec (w (Fin.last m)) :: rows (fun i => w i.castSucc) := revVec_succ _

private theorem rows_tail {m n : ℕ} (w : Fin m → Fin (n + 1) → ℕ) :
    (rows w).map List.tail = rows (fun i j => w i j.castSucc) := by
  induction m with
  | zero => simp [rows, revVec]
  | succ m ih =>
    rw [rows_succ, rows_succ (fun i j => w i j.castSucc), List.map_cons, revVec_succ]
    simp [ih]

private theorem insert_tail (p : List Shape) (xs : List ℕ) :
    (insertRow p xs).tail = insertRow p.tail xs.tail := by
  cases p <;> cases xs <;> simp [insertRow]

private theorem encode_tail (n : ℕ) (xs : List (List ℕ)) :
    (encode (n + 1) xs).1.tail = (encode n (xs.map List.tail)).1 := by
  induction xs with
  | nil => simp [encode, List.replicate_succ]
  | cons x xs ih => simp [encode, insert_tail, ih]

private theorem insert_front (p : List Shape) (v : List ℕ) {x : ℕ} (hp : p ≠ []) :
    tip (insertRow p (x :: v)) 0 = x + max (tip p 0) (tip (insertRow p.tail v) 0) := by
  cases p with
  | nil => contradiction
  | cons b p => simp [tip, insertRow, put, Nat.add_comm]

private theorem first_row : ∀ {m n : ℕ} (w : Fin m → Fin n → ℕ),
    tip (encode n (rows w)).1 0 = passageAux m n w
  | 0, n, w => by simp [rows, revVec, encode, tip_replicate, passageAux]
  | m + 1, 0, w => by
    have hl := (encode_spec 0 (rows w) (rows_rect w)).2.2.2.1
    rw [List.length_eq_zero_iff.mp hl, passageAux]
    rfl
  | m + 1, n + 1, w => by
    let top := fun (i : Fin m) j => w i.castSucc j
    let left := fun (i : Fin (m + 1)) (j : Fin n) => w i j.castSucc
    have hlen := (encode_spec (n + 1) (rows top) (rows_rect top)).2.2.2.1
    have hnon : (encode (n + 1) (rows top)).1 ≠ [] := by
      intro he
      simp [he] at hlen
    have htail := encode_tail n (rows top)
    rw [rows_tail] at htail
    rw [passageAux, ← first_row top, ← first_row left, rows_succ w]
    simp only [encode, revVec_succ (w (Fin.last m))]
    rw [insert_front _ _ hnon, htail, rows_succ left]
    rfl

/-! ### Branching of binomial determinants

Adjacent row differences telescope by Pascal’s identity. Expanding the remaining minor by
multilinearity makes the predecessor coordinates independent intervals. -/

private def pascal {n : ℕ} (h : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of (fun i j => ((h i).choose j : ℝ))
private def minorDim {n : ℕ} (h : Fin n → ℕ) := (pascal h).det
private abbrev Intervals {n : ℕ} (h : Fin (n + 1) → ℕ) :=
  (i : Fin n) → ↥(Ico (h i.castSucc) (h i.succ))

private theorem choose_interval (a b k : ℕ) (hab : a ≤ b) :
    (∑ x ∈ Ico a b, (x.choose k : ℝ)) = (b.choose (k + 1) : ℝ) - a.choose (k + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

private def diffMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i j => (if j = i then 1 else 0) - (if j.val + 1 = i.val then 1 else 0)

private theorem det_diffMat (n : ℕ) : (diffMat n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [diffMat]
  · intro i j hij
    change i < j at hij
    have hn : ¬(j.val + 1 = i.val) := by omega
    simp [diffMat, hij.ne', hn]

private theorem diffMat_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : (diffMat n * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, diffMat, ite_mul]

private theorem diffMat_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) (j : Fin (n + 1)) :
    (diffMat n * A) i.succ j = A i.succ j - A i.castSucc j := by
  have he (k : Fin (n + 1)) : k.val + 1 = i.succ.val ↔ k = i.castSucc := by
    simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, diffMat, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    he, sum_sub_distrib]
  simp

private theorem dim_branch {n : ℕ} (h : Fin (n + 1) → ℕ) (hh : Monotone h) :
    minorDim h = ∑ g : Intervals h, minorDim (fun i => (g i).val) := by
  let A := pascal h
  let B := diffMat n * A
  have hdet : A.det = B.det := by simp [B, Matrix.det_mul, det_diffMat]
  have h0 : B 0 0 = 1 := by simp [B, diffMat_zero, A, pascal]
  have hS (i : Fin n) : B i.succ 0 = 0 := by simp [B, diffMat_succ, A, pascal]
  have hminor : A.det = (B.submatrix Fin.succ Fin.succ).det := by
    rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [h0, hS]
  let v (i : Fin n) (k : ↥(Ico (h i.castSucc) (h i.succ))) (j : Fin n) := (k.val.choose j : ℝ)
  have hc : B.submatrix Fin.succ Fin.succ = fun i => ∑ k, v i k := by
    ext i j
    change (diffMat n * A) i.succ j.succ = _
    rw [diffMat_succ]
    simp only [v, Finset.sum_apply]
    rw [Finset.sum_coe_sort (Ico (h i.castSucc) (h i.succ)) (fun x : ℕ => (x.choose j : ℝ))]
    exact (choose_interval _ _ _ (hh (Fin.castSucc_le_succ i))).symm
  rw [show minorDim h = A.det from rfl, hminor, hc]
  exact (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap.map_sum v

/-! ### Counting semistandard tableaux

Shift and reverse the row lengths to obtain strictly increasing particle coordinates. Deleting
the last strip gives exactly the interval choices in the determinant recurrence. Thus its
determinant counts chains, and evaluation on falling factorials gives the Weyl product. -/

private def pad (n : ℕ) (a : Shape) (i : Fin n) := a i.rev.val + i.val
private def unpad {n : ℕ} (h : Fin n → ℕ) (k : ℕ) :=
  if hk : k < n then h (⟨k, hk⟩ : Fin n).rev - (⟨k, hk⟩ : Fin n).rev.val else 0

private theorem antitone_tip {p : List Shape} (hp : valid p) : Antitone (tip p) := by
  cases p with
  | nil => exact antitone_const
  | cons b p =>
    apply antitone_nat_of_succ_le
    exact fun i => ((hp.2 i).1.trans (hp.2 i).2)

private theorem inc_pad {n : ℕ} {a : Shape} (ha : Antitone a) : StrictMono (pad n a) := by
  intro i j hij
  have hrev : j.rev.val ≤ i.rev.val := (Fin.rev_lt_rev.mpr hij).le
  have h₁ := ha hrev
  have h₂ : i.val < j.val := hij
  exact Nat.add_lt_add_of_le_of_lt h₁ h₂

private theorem pad_unpad {n : ℕ} {h : Fin n → ℕ} (hh : ∀ i, i.val ≤ h i) :
    pad n (unpad h) = h := by
  funext i
  simp only [pad, unpad, dite_eq_left i.rev.isLt]
  change h i.rev.rev - i.rev.rev.val + i.val = h i
  rw [Fin.rev_rev, Nat.sub_add_cancel (hh i)]

private theorem unpad_pad {n : ℕ} (a : Shape) (hv : ∀ k, n ≤ k → a k = 0) :
    unpad (pad n a) = a := by
  funext k
  by_cases hk : k < n
  · simp [unpad, hk, pad]
  · simp [unpad, hk, hv k (Nat.le_of_not_gt hk)]

private theorem below_intervals {n : ℕ} {a b : Shape} (hab : between a b) (i : Fin n) :
    pad n a i ∈ Ico (pad (n + 1) b i.castSucc) (pad (n + 1) b i.succ) := by
  have h₁ := hab i.rev.val
  have hEq : i.castSucc.rev.val = i.rev.val + 1 := by simp [Fin.rev]; omega
  have hEq' : i.succ.rev.val = i.rev.val := by simp [Fin.rev]
  simp only [mem_Ico, pad, hEq, hEq', Fin.val_castSucc, Fin.val_succ]
  omega

private theorem inc_interval {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : StrictMono h)
    (g : Intervals h) : StrictMono (fun i => (g i).val) := by
  intro i j hij
  exact (mem_Ico.mp (g i).property).2.trans_le
    ((hh.monotone (show i.succ ≤ j.castSucc from hij)).trans (mem_Ico.mp (g j).property).1)

private theorem val_le_inc {n : ℕ} {h : Fin n → ℕ} (hh : StrictMono h) (i : Fin n) :
    i.val ≤ h i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hh i.castSucc_lt_succ))

private theorem between_unpad {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : StrictMono h)
    (g : Intervals h) : between (unpad (fun i => (g i).val)) (unpad h) := by
  intro k
  by_cases hk : k < n
  · let i := (⟨k, hk⟩ : Fin n).rev
    have h₁ : (g i).val ∈ Ico (h i.castSucc) (h i.succ) := (g i).property
    obtain ⟨hl, hu⟩ := mem_Ico.mp h₁
    have hA : (⟨k + 1, by omega⟩ : Fin (n + 1)).rev = i.castSucc := by
      ext; simp [i, Fin.rev]
    have hB : (⟨k, by omega⟩ : Fin (n + 1)).rev = i.succ := by
      ext; simp [i, Fin.rev]; omega
    have hVC := val_le_inc hh i.castSucc
    have hVS := val_le_inc hh i.succ
    simp only [unpad, dite_eq_left hk, dite_eq_left (show k < n + 1 by omega),
      dite_eq_left (show k + 1 < n + 1 by omega), hA, hB]
    change h i.castSucc - i.val ≤ (g i).val - i.val ∧ (g i).val - i.val ≤ h i.succ - (i.val + 1)
    omega
  · simp [unpad, hk, show ¬k + 1 < n + 1 by omega]

private abbrev Chains (n : ℕ) (a : Shape) :=
  {p : List Shape // valid p ∧ p.length = n ∧ tip p = a}

private def truncate {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : StrictMono h)
    (p : Chains (n + 1) (unpad h)) :
    Σ g : Intervals h, Chains n (unpad (fun i => (g i).val)) := by
  obtain ⟨p, hp, hlen, htip⟩ := p
  cases p with
  | nil => simp at hlen
  | cons b p =>
    change b = _ at htip
    subst b
    have hlen' : p.length = n := by simpa using hlen
    let g (i : Fin n) : ↥(Ico (h i.castSucc) (h i.succ)) :=
      ⟨pad n (tip p) i, by simpa only [pad_unpad (val_le_inc hh)] using below_intervals hp.2 i⟩
    exact ⟨g, p, hp.1, hlen', (unpad_pad (tip p) (fun k hk => beyond hp.1 (hlen' ▸ hk))).symm⟩

private def extendChain {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : StrictMono h)
    (x : Σ g : Intervals h, Chains n (unpad (fun i => (g i).val))) : Chains (n + 1) (unpad h) :=
  ⟨unpad h :: x.2.val, ⟨x.2.property.1, by rw [x.2.property.2.2]; exact between_unpad hh x.1⟩,
    by simp [x.2.property.2.1], rfl⟩

private theorem equal_chain {n : ℕ} {a b : Shape} (he : a = b) {x : Chains n a} {y : Chains n b}
    (hxy : x.val = y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext hxy)

private def chainEquiv {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : StrictMono h) :
    Chains (n + 1) (unpad h) ≃ Σ g : Intervals h, Chains n (unpad (fun i => (g i).val)) where
  toFun := truncate hh
  invFun := extendChain hh
  left_inv p := by
    obtain ⟨lst, hP, hL, hT⟩ := p
    cases lst with
    | nil => simp at hL
    | cons b p =>
      change b = unpad h at hT
      subst b
      rfl
  right_inv x := by
    let y := truncate hh (extendChain hh x)
    have hEq : y.1 = x.1 := by
      funext i
      apply Subtype.ext
      change pad n (tip x.2.val) i = (x.1 i).val
      rw [x.2.property.2.2, pad_unpad (val_le_inc (inc_interval hh x.1))]
    exact Sigma.ext hEq (equal_chain
      (congrArg (fun g : Intervals h => unpad (fun i => (g i).val)) hEq) rfl)

private abbrev empty_chain {h : Fin 0 → ℕ} : Unique (Chains 0 (unpad h)) := by
  have hz : unpad h = 0 := by ext k; simp [unpad]
  refine ⟨⟨⟨[], trivial, rfl, hz.symm⟩⟩, fun p => Subtype.ext ?_⟩
  exact List.length_eq_zero_iff.mp p.2.2.1

private theorem chain_finite_card : ∀ {n : ℕ} (h : Fin n → ℕ) (_ : StrictMono h),
    Finite (Chains n (unpad h)) ∧ (Nat.card (Chains n (unpad h)) : ℝ) = minorDim h
  | 0, h, _ => by
    let instEmpty := empty_chain (h := h)
    exact ⟨inferInstance, by simp [minorDim]⟩
  | n + 1, h, hh => by
    let T (g : Intervals h) := Chains n (unpad (fun i => (g i).val))
    have ih (g : Intervals h) := chain_finite_card (fun i => (g i).val) (inc_interval hh g)
    let instFib (g : Intervals h) : Finite (T g) := (ih g).1
    let e : Chains (n + 1) (unpad h) ≃ Σ g, T g := chainEquiv hh
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, dim_branch h hh.monotone]
    exact sum_congr rfl fun g _ => (ih g).2

private theorem weyl {n : ℕ} (h : Fin n → ℕ) :
    (∏ i : Fin n, (Nat.factorial i : ℝ)) * minorDim h =
      (Matrix.vandermonde (fun i => (h i : ℝ))).det := by
  unfold minorDim
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun i => descPochhammer ℝ i) (fun i => descPochhammer_natDegree ℝ i)
    (fun i => monic_descPochhammer ℝ i)]
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [pascal, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]

/-! ### Padding a shape to a larger alphabet

The leading block of the padded binomial matrix is unit lower triangular. Rescaling the rows
and columns of the remaining block supplies one binomial factor per particle. -/

private theorem rectangular_dim (a n : ℕ) (s : Shape) (hv : ∀ k, n ≤ k → s k = 0) :
    let h := pad n s
    (∏ j : Fin n, ((a + j.val).choose a : ℝ)) * minorDim (pad (a + n) s) =
      (∏ i, ((a + h i).choose a : ℝ)) * minorDim h := by
  let h := pad n s
  let B := (pascal (pad (a + n) s)).submatrix finSumFinEquiv finSumFinEquiv
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ((a + h i).choose (a + j.val) : ℝ))
  have left (i : Fin a) : pad (a + n) s (i.castAdd n) = i.val := by
    have hi : n ≤ (i.castAdd n).rev.val := by simp [Fin.rev]; omega
    simp only [pad, hv _ hi, zero_add, Fin.val_castAdd]
  have right (i : Fin n) : pad (a + n) s (Fin.natAdd a i) = a + h i := by
    have hi : (Fin.natAdd a i).rev.val = i.rev.val := by simp [Fin.rev]; omega
    change s (Fin.natAdd a i).rev.val + (a + i.val) = a + (s i.rev.val + i.val)
    rw [hi]
    omega
  have hTL : B.toBlocks₁₁ = pascal (fun i : Fin a => i.val) := by
    ext i j
    change ((pad _ s (i.castAdd n)).choose j.val : ℝ) = _
    rw [left]
    rfl
  have hTR : B.toBlocks₁₂ = 0 := by
    ext i j
    change ((pad _ s (i.castAdd n)).choose (a + j.val) : ℝ) = 0
    simp [left, Nat.choose_eq_zero_of_lt (show i.val < a + j.val by omega)]
  have hBR : B.toBlocks₂₂ = L := by
    ext i j
    change ((pad _ s (Fin.natAdd a i)).choose (a + j.val) : ℝ) = _
    rw [right]
    rfl
  have hdetTL : (pascal fun i : Fin a => i.val).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [pascal]
    · intro i j hij
      change ((i.val.choose j.val : ℕ) : ℝ) = 0
      exact_mod_cast Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)
  have he : minorDim (pad (a + n) s) = L.det := by
    change (pascal _).det = _
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    change B.det = _
    rw [← Matrix.fromBlocks_toBlocks B, hTR, hTL, hBR,
      Matrix.det_fromBlocks_zero₁₂, hdetTL, one_mul]
  dsimp only
  rw [he, ← Matrix.det_mul_row]
  change _ = (∏ i, ((a + h i).choose a : ℝ)) * (pascal h).det
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  change ((a + j.val).choose a : ℝ) * ((a + h i).choose (a + j.val) : ℝ) = _
  rw [mul_comm, ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right a j.val)]
  simp [pascal]

private theorem weight_vdm (a n : ℕ) (q : ℝ) (h : Fin n → ℕ) :
    weight (a + n) n q h = (Matrix.vandermonde (fun i => (h i : ℝ))).det ^ 2 *
      (∏ i, ((a + h i).choose a : ℝ)) * q ^ ∑ i, h i := by
  delta weight
  rw [Matrix.det_vandermonde, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    mul_assoc]
  congr 1
  · simp only [← Finset.prod_pow]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    ring
  · simp [Nat.add_comm, Nat.choose_symm_add (a := a)]

/-! ### Fibers of the shape map

For a fixed final shape, invert the growth diagram from its two boundary chains. Every matrix
in the fiber has the same total weight and last-passage time. -/

private abbrev Increasing (n : ℕ) := {h : Fin n → ℕ // StrictMono h}
private def shapeOf {m n : ℕ} (w : Fin m → Fin n → ℕ) : Increasing n :=
  ⟨pad n (tip (encode n (rows w)).1), inc_pad (antitone_tip (encode_spec n _ (rows_rect w)).1)⟩

private theorem revVec_injective {α : Type} {n : ℕ} : Function.Injective (@revVec n α) := by
  intro f g he
  exact List.ofFn_injective (List.reverse_inj.mp he)

private theorem revVec_surjective {α : Type} {n : ℕ} (p : List α) (hp : p.length = n) :
    ∃ f : Fin n → α, revVec f = p := by
  rw [← List.length_reverse] at hp
  subst n
  exact ⟨p.reverse.get, by rw [revVec, List.ofFn_get, List.reverse_reverse]⟩

private theorem rows_injective {m n : ℕ} : Function.Injective (@rows m n) := by
  intro f g he
  have he' := revVec_injective he
  funext i
  exact revVec_injective (congrFun he' i)

private theorem rows_surjective {m n : ℕ} (xs : List (List ℕ)) (hm : xs.length = m)
    (hn : ∀ x ∈ xs, x.length = n) : ∃ w : Fin m → Fin n → ℕ, rows w = xs := by
  obtain ⟨f, hf⟩ := revVec_surjective xs hm
  have hlen (i : Fin m) : (f i).length = n := by
    apply hn
    rw [← hf]
    simp [revVec, List.mem_ofFn]
  choose v hv using (fun i => revVec_surjective (f i) (hlen i))
  exact ⟨v, by simpa only [rows, hv] using hf⟩

private def matrixFiber (m n : ℕ) (h : Increasing n) :=
  {w : Fin m → Fin n → ℕ // shapeOf w = h}

private noncomputable def fiberEquiv {m n : ℕ} (h : Increasing n) :
    matrixFiber m n h ≃ Chains n (unpad h.val) × Chains m (unpad h.val) := by
  let forward (u : matrixFiber m n h) : Chains n (unpad h.val) × Chains m (unpad h.val) := by
    let r := encode n (rows u.val)
    have hs := encode_spec n _ (rows_rect u.val)
    have hz (k : ℕ) (hk : n ≤ k) := beyond hs.1 (hs.2.2.2.1 ▸ hk)
    have he : tip r.1 = unpad h.val := by
      rw [← u.property]
      exact (unpad_pad _ hz).symm
    exact (⟨r.1, hs.1, hs.2.2.2.1, he⟩,
      ⟨r.2, hs.2.1, hs.2.2.2.2.1.trans (by simp [rows, revVec]), hs.2.2.1.symm.trans he⟩)
  apply Equiv.ofBijective forward
  constructor
  · intro u v he
    apply Subtype.ext
    apply rows_injective
    have hu := (encode_spec n _ (rows_rect u.val)).2.2.2.2.2
    have hv := (encode_spec n _ (rows_rect v.val)).2.2.2.2.2
    rw [← hu, ← hv]
    exact congrArg₂ decode (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)
  · intro ⟨p, q⟩
    obtain ⟨hrect, hlen, henc⟩ := decode_spec p.val q.val p.property.1 q.property.1
      (p.property.2.2.trans q.property.2.2.symm)
    obtain ⟨w, hw⟩ := rows_surjective _ (hlen.trans q.property.2.1)
      (fun x hx => (hrect x hx).trans p.property.2.1)
    rw [p.property.2.1, ← hw] at henc
    have hshape : shapeOf w = h := by
      apply Subtype.ext
      change pad n (tip (encode n (rows w)).1) = h.val
      rw [henc, p.property.2.2, pad_unpad (val_le_inc h.property)]
    refine ⟨⟨w, hshape⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact congrArg Prod.fst henc
    · exact congrArg Prod.snd henc

private theorem level_info {m n : ℕ} (w : Fin m → Fin n → ℕ) :
    let s := tip (encode n (rows w)).1
    volume n s = ∑ i, ∑ j, w i j := by
  dsimp only
  have hv := volume_encode n (rows w) (rows_rect w)
  have hs := encode_spec n _ (rows_rect w)
  have hz := beyond hs.1 (k := n) hs.2.2.2.1.le
  simp only [volume, Finset.sum_range_succ, hz, add_zero] at hv
  simpa [volume, rows, revVec, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hv

/-! ### Weight of a shape

The product of the two tableau counts times the geometric mass differs from the Meixner weight
by a constant independent of the shape. The first part gives the cutoff on the largest particle. -/

private def shifts (n : ℕ) := ∑ i : Fin n, i.val
private def factor (a n : ℕ) : ℝ :=
  (∏ i : Fin n, ((a + i.val).choose a : ℝ)) * (∏ i : Fin n, (Nat.factorial i : ℝ)) ^ 2

private theorem weight_of_shape {a n : ℕ} (h : Increasing n) (q : ℝ) :
    Finite (matrixFiber (a + n) n h) ∧
    factor a n * (Nat.card (matrixFiber (a + n) n h) : ℝ) *
      q ^ volume n (unpad h.val) * q ^ shifts n = weight (a + n) n q h.val := by
  let s := unpad h.val
  have hv (k : ℕ) (hk : n ≤ k) : s k = 0 := by simp [s, unpad, Nat.not_lt.mpr hk]
  have hanti : Antitone s := by
    cases n with
    | zero => exact antitone_nat_of_succ_le fun i => by simp [s, unpad]
    | succ n =>
      let g (i : Fin n) : ↥(Ico (h.val i.castSucc) (h.val i.succ)) :=
        ⟨h.val i.castSucc, mem_Ico.mpr ⟨le_rfl, h.property i.castSucc_lt_succ⟩⟩
      have hb := between_unpad h.property g
      exact antitone_nat_of_succ_le fun k => (hb k).1.trans (hb k).2
  have hm := chain_finite_card (pad (a + n) s) (inc_pad hanti)
  have hu := unpad_pad (n := a + n) s (fun k hk => hv k (by omega))
  rw [hu] at hm
  have hn := chain_finite_card h.val h.property
  let instN : Finite (Chains n s) := hn.1
  let instM : Finite (Chains (a + n) s) := hm.1
  let e := fiberEquiv (m := a + n) h
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, hn.2, hm.2, weight_vdm]
  have hp : pad n s = h.val := pad_unpad (val_le_inc h.property)
  have hd := rectangular_dim a n s hv
  dsimp only at hd
  rw [hp] at hd
  have hx : (∑ i, h.val i) = volume n s + shifts n := by
    rw [← hp]
    simp only [pad, sum_add_distrib, volume, shifts, ← Fin.sum_univ_eq_sum_range]
    exact congrArg (· + _) (Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n) (fun i => s i.val))
  rw [hx, pow_add]
  unfold factor
  rw [show (∏ i : Fin n, ((a + i.val).choose a : ℝ)) * (∏ i : Fin n, (Nat.factorial i : ℝ)) ^ 2 *
    (minorDim h.val * minorDim (pad (a + n) s)) =
    ((∏ i : Fin n, (Nat.factorial i : ℝ)) * minorDim h.val) *
      (∏ i : Fin n, (Nat.factorial i : ℝ)) *
      ((∏ i : Fin n, ((a + i.val).choose a : ℝ)) * minorDim (pad (a + n) s)) by ring,
    hd, ← weyl]
  ring

private theorem shape_volume {m n : ℕ} (w : Fin m → Fin n → ℕ) :
    volume n (unpad (shapeOf w).val) = ∑ i, ∑ j, w i j := by
  have hs := encode_spec n _ (rows_rect w)
  change volume n (unpad (pad n _)) = _
  rw [unpad_pad _ (fun k hk => beyond hs.1 (hs.2.2.2.1.le.trans hk))]
  exact level_info w

private theorem cutoff_iff {m n : ℕ} (hn : 0 < n) {w : Fin m → Fin n → ℕ} {t : ℝ} :
    (∀ i, ((shapeOf w).val i : ℝ) ≤ t + n - 1) ↔ (passage m n w : ℝ) ≤ t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let h := shapeOf w
  have hm : (∀ i, (h.val i : ℝ) ≤ t + (n + 1 : ℕ) - 1) ↔
      (h.val (Fin.last n) : ℝ) ≤ t + (n + 1 : ℕ) - 1 := by
    refine ⟨fun H => H _, fun H i => le_trans ?_ H⟩
    exact_mod_cast h.property.monotone (Fin.le_last i)
  rw [hm]
  have hl : h.val (Fin.last n) = passage m (n + 1) w + n := by
    rw [path_eq_aux]
    simp only [h, shapeOf, pad, Fin.rev_last, Fin.val_zero, Fin.val_last, first_row]
  rw [hl]
  push_cast
  constructor <;> intro ht <;> linarith

/-! ### Removing the ordering constraint

Sorting identifies injective tuples with an increasing tuple and a permutation. Tuples with
colliding coordinates have zero weight. -/

private abbrev Distinct (n : ℕ) := {h : Fin n → ℕ // Function.Injective h}

private theorem sorted_perm {n : ℕ} (h : Increasing n) (s : Equiv.Perm (Fin n)) :
    (h.val ∘ s) ∘ Tuple.sort (h.val ∘ s) = h.val := by
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
    Tuple.sort_eq_refl_iff_monotone.mpr h.property.monotone]
  rfl

private noncomputable def orderEquiv (n : ℕ) : Increasing n × Equiv.Perm (Fin n) ≃ Distinct n := by
  let permute (z : Increasing n × Equiv.Perm (Fin n)) : Distinct n :=
    ⟨z.1.val ∘ z.2, z.1.property.injective.comp z.2.injective⟩
  apply Equiv.ofBijective permute
  constructor
  · rintro ⟨h, s⟩ ⟨k, r⟩ he
    have hvec : h.val ∘ s = k.val ∘ r := congrArg Subtype.val he
    have hs : h = k := Subtype.ext ((sorted_perm h s).symm.trans ((congrArg
      (fun v : Fin n → ℕ => v ∘ Tuple.sort v) hvec).trans (sorted_perm k r)))
    subst k
    have hperm : s = r := Equiv.ext fun i => h.property.injective (congrFun hvec i)
    rw [hperm]
  · intro ⟨h, hi⟩
    let s := Tuple.sort h
    have hs : StrictMono (h ∘ s) :=
      (Tuple.monotone_sort h).strictMono_of_injective (hi.comp s.injective)
    exact ⟨(⟨h ∘ s, hs⟩, s.symm), Subtype.ext (by ext i; simp [permute, Function.comp_apply])⟩

private theorem symmetrize {n : ℕ} (f : (Fin n → ℕ) → ℝ) (hs : Summable f)
    (hzero : ∀ h, ¬Function.Injective h → f h = 0)
    (hinv : ∀ (h : Fin n → ℕ) (s : Equiv.Perm (Fin n)), f (h ∘ s) = f h) :
    (∑' h, f h) = (n.factorial : ℝ) * ∑' h : Increasing n, f h.val := by
  classical
  let D : Set (Fin n → ℕ) := {h | Function.Injective h}
  have hsup : Function.support f ⊆ D := fun h hv => by
    by_contra hn
    exact hv (hzero h hn)
  rw [← tsum_subtype_eq_of_support_subset hsup]
  change (∑' x : Distinct n, f x.val) = _
  rw [← (orderEquiv n).tsum_eq (fun x => f x.val)]
  have hsub : Summable (fun x : Distinct n => f x.val) := hs.subtype (fun h => Function.Injective h)
  have hprod : Summable (fun z : Increasing n × Equiv.Perm (Fin n) => f (z.1.val ∘ z.2)) :=
    (orderEquiv n).summable_iff (f := fun x : Distinct n => f x.val) |>.mpr hsub
  have hsum := hprod.tsum_prod
  change (∑' z : Increasing n × Equiv.Perm (Fin n), f (z.1.val ∘ z.2)) = _
  change (∑' z : Increasing n × Equiv.Perm (Fin n), f (z.1.val ∘ z.2)) = _ at hsum
  rw [hsum]
  change (∑' h : Increasing n, ∑' s : Equiv.Perm (Fin n), f (h.val ∘ s)) = _
  simp only [hinv, tsum_fintype, Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, tsum_mul_left]

private theorem weight_perm {a n : ℕ} (q : ℝ) (h : Fin n → ℕ) (s : Equiv.Perm (Fin n)) :
    weight (a + n) n q (h ∘ s) = weight (a + n) n q h := by
  have he : (vandermonde fun i => ((h ∘ s) i : ℝ)) =
      (vandermonde fun i => (h i : ℝ)).submatrix s id := rfl
  rw [weight_vdm, weight_vdm, he, Matrix.det_permute, mul_pow]
  have hs : ((s.sign : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s.sign with he | he <;> simp [he]
  simp only [hs, one_mul, Function.comp_apply]
  rw [Equiv.prod_comp s (fun i => ((a + h i).choose a : ℝ)), Equiv.sum_comp s h]

private theorem repeated_zero {a n : ℕ} (q : ℝ) (h : Fin n → ℕ) (hi : ¬Function.Injective h) :
    weight (a + n) n q h = 0 := by
  rw [weight_vdm]
  obtain ⟨i, j,hij, hne⟩ := Function.not_injective_iff.mp hi
  rw [Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i, j,by exact_mod_cast hij, hne⟩]
  simp

/-! ### Joint law and normalization

Independence gives the mass of each matrix. Grouping these atoms by shape and comparing the
restricted event with the whole space eliminates all shape-independent constants. -/

private def sample {m n : ℕ} {Ω : Type*} (W : Fin m × Fin n → Ω → ℕ) (ω : Ω) : Fin m → Fin n → ℕ :=
  fun i j => W (i, j) ω

private theorem atom_mass {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Fin m × Fin n → Ω → ℕ} (hind : iIndepFun W μ) {q : ℝ}
    (hgeom : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k) (v : Fin m → Fin n → ℕ) :
    μ.real ((sample W) ⁻¹' {v}) = (1 - q) ^ (m * n) * q ^ (∑ i, ∑ j, v i j) := by
  let T (i : Fin m × Fin n) : Set ℕ := {v i.1 i.2}
  have he : (sample W) ⁻¹' {v} = ⋂ i ∈ Finset.univ, W i ⁻¹' T i := by
    ext ω
    simp [sample, T, funext_iff, Prod.forall]
  have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind univ (sets := T)
    (fun i _ => measurableSet_singleton _)
  rw [measureReal_def, he, h, ENNReal.toReal_prod]
  simp only [T, ← measureReal_def, hgeom, Finset.prod_mul_distrib, prod_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Fintype.sum_prod_type]

private theorem atomic_sum {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → X} (hA : Measurable A) (s : Set X) :
    HasSum (s.indicator (fun x => μ.real (A ⁻¹' {x}))) (μ.real (A ⁻¹' s)) := by
  apply hasSum_subtype_iff_indicator.mp
  have he := tsum_measure_preimage_singleton (μ := μ) (Set.to_countable s)
    (fun x _ => (measurableSet_singleton x).preimage hA)
  have hn : ∑' x : s, μ (A ⁻¹' {x.val}) ≠ ⊤ := by rw [he]; finiteness
  rw [measureReal_def, ← he, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  exact ENNReal.hasSum_toReal hn

private theorem mass_sorted {a n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Fin (a + n) × Fin n → Ω → ℕ} (hw : ∀ i, Measurable (W i))
    (hind : iIndepFun W μ) {q : ℝ} (hgeom : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k)
    (s : Set (Fin n → ℕ)) :
    (1 - q) ^ ((a + n) * n) * (∑' h : Increasing n, s.indicator (weight (a + n) n q) h.val) =
      (factor a n * q ^ shifts n) *
        μ.real {ω | (shapeOf (sample W ω)).val ∈ s} := by
  classical
  let E := {v : Fin (a + n) → Fin n → ℕ | (shapeOf v).val ∈ s}
  have hx := atomic_sum (μ := μ) (A := sample W)
    (Measurable.of_eval fun i => Measurable.of_eval fun j => hw (i, j)) E
  have hsum := (hx.tsum_fiberwise (@shapeOf (a + n) n)).mul_left (factor a n * q ^ shifts n)
  rw [← tsum_mul_left]
  apply HasSum.tsum_eq
  apply hsum.congr_fun
  intro h
  change _ = _ * ∑' v : matrixFiber (a + n) n h,
    E.indicator (fun x => μ.real (sample W ⁻¹' {x})) v.val
  have hf (v : matrixFiber (a + n) n h) : v.val ∈ E ↔ h.val ∈ s := by
    change (shapeOf v.val).val ∈ s ↔ _
    rw [v.property]
  by_cases hh : h.val ∈ s
  · have hu (v : matrixFiber (a + n) n h) : μ.real (sample W ⁻¹' {v.val}) =
        (1 - q) ^ ((a + n)*n) * q ^ volume n (unpad h.val) := by
      rw [atom_mass hind hgeom, ← shape_volume, v.property]
    simp only [Set.indicator_apply, hh, hf, ite_true, hu, tsum_const, nsmul_eq_mul]
    rw [← (weight_of_shape h q).2]
    ring
  · simp [hf, hh]

private theorem mass_all {a n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Fin (a + n) × Fin n → Ω → ℕ} (hw : ∀ i, Measurable (W i))
    (hind : iIndepFun W μ) {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (hgeom : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k)
    (s : Set (Fin n → ℕ)) (hperm : ∀ h (p : Equiv.Perm (Fin n)), h ∘ p ∈ s ↔ h ∈ s) :
    (1 - q) ^ ((a + n) * n) * (∑' h, s.indicator (weight (a + n) n q) h) =
      (n.factorial * (factor a n * q ^ shifts n)) *
        μ.real {ω | (shapeOf (sample W ω)).val ∈ s} := by
  classical
  have hsum := (summable_weight_and_normalizer_pos (a + n) n hq h1).1.indicator s
  rw [symmetrize _ hsum]
  · calc
      _ = (n.factorial : ℝ) * ((1 - q) ^ ((a + n) * n) *
          ∑' h : Increasing n, s.indicator (weight (a + n) n q) h.val) := by ring
      _ = _ := by rw [mass_sorted hw hind hgeom]; ring
  · intro h hn
    simp [Set.indicator_apply, repeated_zero q h hn]
  · intro h p
    simp only [Set.indicator_apply, hperm, weight_perm]

end Growth

open Growth MeasureTheory

/-- **Meixner law for geometric last-passage percolation.** Let $M\ge N\ge1$ and $0<q<1$.
Suppose the measurable site weights are independent and each takes the value $k\ge0$ with
probability $(1 - q)q^k$. Let $G$ be the largest total weight along an up-right path across the
grid, including both endpoints. The Meixner weight $W$ is summable, its sum $Z$ is strictly
positive, and for every real $t$,
$\mathbb P(G\le t)=Z^{-1}\sum_{h:\,\forall i,\; h_i\le t+N-1}W(h)$.
The sum is over all labeled tuples of nonnegative integers, not just ordered ones. This includes
one-column rectangles and negative thresholds.

Source: [K. Johansson, *Shape fluctuations and random matrices* (§1, Proposition 1.3, (1.13);
§2.1, Lemmas 2.1–2.3)][johansson2000shape] (not read; unverified). -/
theorem meixnerLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M N : ℕ) (hm : N ≤ M) (hn : 1 ≤ N) {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (W : Fin M × Fin N → Ω → ℕ) (hw : ∀ i, Measurable (W i)) (hind : iIndepFun W μ)
    (hgeom : ∀ i k, μ.real ((W i) ⁻¹' {k}) = (1 - q) * q ^ k) :
    Summable (weight M N q) ∧ 0 < normalizer M N q ∧ ∀ t : ℝ,
      μ.real {ω | (passage M N (fun i j => W (i, j) ω) : ℝ) ≤ t} =
        (normalizer M N q)⁻¹ * restrictedMass M N q t := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hsum, hpos⟩ := summable_weight_and_normalizer_pos (a + N) N hq h1
  refine ⟨hsum, hpos, fun t => ?_⟩
  let c := (1 - q) ^ ((a + N) * N)
  let K := (N.factorial : ℝ) * (factor a N * q ^ shifts N)
  have ht : c * normalizer (a + N) N q = K := by
    delta normalizer
    simpa [c, K] using mass_all hw hind hq h1 hgeom Set.univ (by simp)
  let U : Set (Fin N → ℕ) := {h | ∀ i, (h i : ℝ) ≤ t + N - 1}
  have hperm (h : Fin N → ℕ) (p : Equiv.Perm (Fin N)) : h ∘ p ∈ U ↔ h ∈ U :=
    (p.surjective.forall (p := fun i => (h i : ℝ) ≤ t + N - 1)).symm
  have he : {ω | (shapeOf (sample W ω)).val ∈ U} =
      {ω | (passage (a + N) N (fun i j => W (i, j) ω) : ℝ) ≤ t} :=
    Set.ext fun ω => cutoff_iff hn (w := sample W ω) (t := t)
  have hr := mass_all hw hind hq h1 hgeom U hperm
  have hmass : (∑' h, U.indicator (weight (a + N) N q) h) = restrictedMass (a + N) N q t := by
    unfold restrictedMass
    apply tsum_congr
    intro h
    rw [Set.indicator_apply]
    by_cases hb : ∀ i, (h i : ℝ) ≤ t + N - 1 <;> simp [U, hb]
  rw [he, hmass] at hr
  change c * restrictedMass (a + N) N q t = K * _ at hr
  have hc : c ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1.ne')
  suffices hx : normalizer (a + N) N q *
      μ.real {ω | (passage (a + N) N (fun i j => W (i, j) ω) : ℝ) ≤ t} =
        restrictedMass (a + N) N q t by
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  apply mul_left_cancel₀ hc
  rw [← mul_assoc, ht, ← hr]

end ProbabilityTheory.GeometricLastPassage
