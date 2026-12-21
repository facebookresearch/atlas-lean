/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.List.MinMax
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Ring

/-!
# Choosing rows of a pseudolinear map by conditional expectation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise asks for a deterministic pseudolinear code near the stated q-ary entropy rate within q^{O(kL+n)} time, and suggests conditional expectations.
Here a greedy row construction proves a finite list bound given independent feature columns, and
counts score evaluations rather than bit operations. -/

public section

namespace InformationTheory.GreedyPseudolinear

open Finset Matrix

/-- **Residual suffix volume.**
For natural numbers $q$ and $e$, define $V(k,u)$ by recursion on $k$: $V(0,u)=1$ if $u\le e$
and $V(0,u)=0$ otherwise, and $V(k+1,u)=V(k,u)+\max\{q-1,0\}\,V(k,u+1)$. Here $k$ plays the
role of the number of remaining positions and $u$ of the mismatches already spent against the
radius $e$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The conditional-expectation hint concerns constructing the pseudolinear encoder.
Here the recursion is defined for this construction, with one matching and q−1 mismatching
choices at the next symbol. -/
@[expose] def volume (q e : ℕ) : ℕ → ℕ → ℕ
  | 0, u => if u ≤ e then 1 else 0
  | k + 1, u => volume q e k u + (q - 1) * volume q e k (u + 1)

variable {F M Y : Type*} [Fintype F] [DecidableEq F]
variable [Fintype M] [Fintype Y] {r : ℕ}

private abbrev miss (a c : F) : ℕ := if a = c then 0 else 1

private lemma vol_step (e k u : ℕ) (c : F) :
    ∑ a : F, volume (Fintype.card F) e k (u + miss a c) = volume (Fintype.card F) e (k + 1) u := by
  rw [← sum_erase_add _ _ (mem_univ c)]
  have he : ∀ a ∈ univ.erase c, miss a c = 1 := fun a ha ↦ ite_eq_right (mem_erase.mp ha).1
  simp [sum_congr rfl (fun a ha ↦ congrArg (fun v ↦ volume (Fintype.card F) e k (u + v)) (he a ha)),
    volume, miss, Nat.add_comm]

private lemma volume_sum (e k u : ℕ) (c : Fin k → F) :
    (∑ w : Fin k → F, if u + (∑ i, miss (w i) (c i)) ≤ e then 1 else 0) =
      volume (Fintype.card F) e k u := by
  induction k generalizing u with
  | zero => simp [volume]
  | succ k ih =>
    let f (w : Fin (k + 1) → F) : ℕ := if u + ∑ i, miss (w i) (c i) ≤ e then 1 else 0
    change ∑ w, f w = _
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ F)).sum_comp f, Fintype.sum_prod_type]
    apply Eq.trans _ (vol_step e k u (c 0)); apply sum_congr rfl; intro a _
    convert ih (u + miss a (c 0)) (fun j ↦ c j.succ) using 1
    apply sum_congr rfl; intro w _
    simp only [f, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.add_assoc]

private theorem volume_ball {n : ℕ} (e : ℕ) (y : Fin n → F) :
    volume (Fintype.card F) e n 0 = (Hamming.ball y e).card := by
  rw [← volume_sum e n 0 y, Hamming.ball]
  symm
  apply Eq.trans (sum_boole (R := ℕ) (fun w ↦ hammingDist y w ≤ e) univ).symm
  apply sum_congr rfl; intro w _
  have h : ∑ i, miss (w i) (y i) = hammingDist y w := by
    apply Eq.trans _ (sum_boole (R := ℕ) (fun i ↦ y i ≠ w i) univ)
    apply sum_congr rfl; intro i _; by_cases hi : y i = w i <;> simp [miss, hi, Ne.symm]
  rw [h, Nat.zero_add]

private def score (F : Type*) [Fintype F] (L e k : ℕ) (p : Y → M → ℕ) : ℕ :=
  ∑ y, ∑ S ∈ (univ : Finset M).powersetCard L, ∏ m ∈ S, volume (Fintype.card F) e k (p y m)

variable [Field F]

private def advance (H : M → Fin r → F) (p : Y → M → ℕ) (c : Y → F) (a : Fin r → F) :=
  fun y m ↦ p y m + miss (H m ⬝ᵥ a) (c y)

private lemma fibers {X B : Type*} [Fintype X] [Fintype B] [AddCommGroup X] [AddCommGroup B]
    (f : X →+ B) (hf : Function.Surjective f) (g : B → ℕ) :
    Fintype.card B * ∑ a, g (f a) = Fintype.card X * ∑ v, g v := by
  classical
  let K := Fintype.card {x // f x = 0}
  have hc (v : B) : Fintype.card {x // f x = v} = K :=
    Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective hf v 0)
  have hh (G : B → ℕ) : ∑ a, G (f a) = K * ∑ v, G v := by
    rw [← Fintype.sum_fiberwise f (fun a ↦ G (f a)), mul_sum]
    apply sum_congr rfl; intro v _; simp [fun x : {x // f x = v} ↦ x.property, hc]
  have hk : Fintype.card X = K * Fintype.card B := by simpa using hh (fun _ ↦ 1)
  rw [hh, hk]; ring

omit [Fintype M] in
private lemma average_witness (H : M → Fin r → F) (S : Finset M)
    (hi : LinearIndependent F (fun i : S ↦ H i.val)) (c : F) (p : M → ℕ) (k e : ℕ) :
    (Fintype.card F) ^ S.card * (∑ a : Fin r → F,
      ∏ m ∈ S, volume (Fintype.card F) e k (p m + miss (H m ⬝ᵥ a) c)) =
    (Fintype.card F) ^ r * ∏ m ∈ S, volume (Fintype.card F) e (k + 1) (p m) := by
  classical
  let B : Matrix S (Fin r) F := fun m ↦ H m.val
  let G (w : S → F) := ∏ m : S, volume (Fintype.card F) e k (p m.val + miss (w m) c)
  have sur : Function.Surjective B.mulVec :=
    (show LinearIndependent F B.row from hi).mulVec_surjective
  have hh := fibers B.mulVecLin.toAddMonoidHom sur G
  have hL (a : Fin r → F) : G (B *ᵥ a) = ∏ m ∈ S, volume (Fintype.card F) e k
      (p m + miss (H m ⬝ᵥ a) c) := prod_coe_sort S
        (fun m ↦ volume (Fintype.card F) e k (p m + miss (H m ⬝ᵥ a) c))
  have hR : ∑ w, G w = ∏ m ∈ S, volume (Fintype.card F) e (k + 1) (p m) := by
    unfold G; rw [← Fintype.prod_sum (fun (i : S) (a : F) ↦ volume (Fintype.card F) e k
      (p i.val + miss a c))]; simp_rw [vol_step]
    exact prod_coe_sort S (fun m ↦ volume (Fintype.card F) e (k + 1) (p m))
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, LinearMap.toAddMonoidHom_coe,
    mulVecLin_apply, hL, hR] using hh

/-- **Scaled average over a single candidate row.**
Let $H$ assign $r$-entry check columns to a finite set of nonzero message indices over a finite
field of size $q$. Assume every $L$-subset gives independent columns. For a finite center index
set, specified next center symbols, and spent distances $p(y,m)$, let $P_k$ sum products of
residual volumes over centers and $L$-subsets. Summing $P_k$ after appending one row over the
$q^r$ rows and multiplying by $q^L$ gives $q^r P_{k+1}$ before that append.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise suggests conditional expectations for fixing the coefficient matrix.
Here independence on every L-subset of supplied columns yields an exact scaled averaging identity
over q^r choices of one row for the residual-volume potential. -/
theorem row_average (H : M → Fin r → F) (e k L : ℕ)
    (hi : ∀ S : Finset M, S.card = L → LinearIndependent F (fun i : S ↦ H i.val))
    (p : Y → M → ℕ) (c : Y → F) :
    (Fintype.card F) ^ L * (∑ a : Fin r → F, ∑ y, ∑ S ∈ (univ : Finset M).powersetCard L,
      ∏ m ∈ S, volume (Fintype.card F) e k (p y m + if H m ⬝ᵥ a = c y then 0 else 1)) =
    (Fintype.card F) ^ r * ∑ y, ∑ S ∈ (univ : Finset M).powersetCard L,
      ∏ m ∈ S, volume (Fintype.card F) e (k + 1) (p y m) := by
  rw [sum_comm]; simp_rw [mul_sum]; apply sum_congr rfl; intro y _
  rw [sum_comm]; apply sum_congr rfl; intro S hS
  rw [← mul_sum]
  have hs := (mem_powersetCard.mp hS).2
  simpa only [hs] using average_witness H S (hi S hs) (c y) (p y) k e

private def pick {X : Type*} [Zero X] (rows : List X) (f : X → ℕ) : X :=
  let scored := rows.map (fun a ↦ (f a, a))
  ((scored.argmin Prod.fst).getD (0, 0)).2

private lemma pick_le {X : Type*} [Zero X] (rows : List X) (f : X → ℕ) {a : X} (ha : a ∈ rows) :
    f (pick rows f) ≤ f a := by
  let scored := rows.map (fun a ↦ (f a, a))
  have hm : (f a, a) ∈ scored := List.mem_map.mpr ⟨a, ha, rfl⟩
  cases h : scored.argmin Prod.fst with
  | none => have hn := List.argmin_eq_none.mp h; simp [hn] at hm
  | some v =>
    obtain ⟨x, hx, hv⟩ := List.mem_map.mp (List.argmin_mem h)
    subst v
    change f (((scored.argmin Prod.fst).getD (0, 0)).2) ≤ _
    rw [h]; exact List.le_of_mem_argmin (f := Prod.fst) hm h

private lemma step_bound (H : M → Fin r → F) (L e k : ℕ)
    (hi : ∀ S : Finset M, S.card = L → LinearIndependent F (fun i : S ↦ H i.val))
    (rows : List (Fin r → F)) (hrows : ∀ a, a ∈ rows) (p : Y → M → ℕ) (c : Y → F) :
    let f a := score F L e k (advance H p c a)
    (Fintype.card F) ^ L * f (pick rows f) ≤ score F L e (k + 1) p := by
  intro f
  have hs := sum_le_sum (s := univ) (fun a _ ↦ pick_le rows f (hrows a))
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hs
  have he : (Fintype.card F) ^ L * ∑ a, f a = (Fintype.card F) ^ r * score F L e (k + 1) p :=
    row_average H e k L hi p c
  have hh := (Nat.mul_le_mul_left ((Fintype.card F) ^ L) hs).trans_eq he
  rw [Nat.mul_left_comm] at hh
  exact Nat.le_of_mul_le_mul_left hh (pow_pos Fintype.card_pos r)

private def build (H : M → Fin r → F) (L e : ℕ) (rows : List (Fin r → F)) :
    (k : ℕ) → (Fin k → Y → F) → (Y → M → ℕ) → (Fin k → Fin r → F) × ℕ
  | 0, _, _ => (Fin.elim0, 0)
  | k + 1, z, p =>
    let a := pick rows (fun v ↦ score F L e k (advance H p (z 0) v))
    let (B, count) := build H L e rows k (fun i ↦ z i.succ) (advance H p (z 0) a)
    (Fin.cons a B, rows.length + count)

private lemma build_bound (H : M → Fin r → F) (L e : ℕ)
    (hi : ∀ S : Finset M, S.card = L → LinearIndependent F (fun i : S ↦ H i.val))
    (rows : List (Fin r → F)) (hrows : ∀ a, a ∈ rows) (k : ℕ) (z : Fin k → Y → F)
    (p : Y → M → ℕ) :
    let B := (build H L e rows k z p).1
    (Fintype.card F ^ L) ^ k * score F L e 0 (fun y m ↦ p y m + ∑ i, miss (H m ⬝ᵥ B i) (z i y)) ≤
      score F L e k p := by
  induction k generalizing p with
  | zero => simp [build]
  | succ k ih =>
    let a := pick rows (fun v ↦ score F L e k (advance H p (z 0) v))
    let p' := advance H p (z 0) a
    let B := (build H L e rows k (fun i ↦ z i.succ) p').1
    have hh := ih (fun i ↦ z i.succ) p'
    have hs := step_bound H L e k hi rows hrows p (z 0)
    have hB : (build H L e rows (k + 1) z p).1 = Fin.cons a B := rfl
    dsimp only; rw [hB]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Nat.add_assoc]
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans hs

/-- **Greedy matrix and row-evaluation counter.**
With finite field $F$, assign each ordinary message an $r$-symbol vector via $H$. For $n$ output
positions, radius $e$ and witness size $L$, choose each coefficient row as the first entry of the
supplied roster that minimizes the sum of residual-volume products over all centers and
$L$-element subsets of messages; when the roster contains every row, this is a minimum over all
rows, and an empty roster gives zero rows. The counter charges one score per roster entry at each
output position.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise asks to construct a list-decodable pseudolinear code.
Here rows are chosen one at a time as the first roster entry of minimum residual-volume score,
with one charge per candidate score. -/
def greedy (H : M → Fin r → F) (n e L : ℕ) (rows : List (Fin r → F)) :
    Matrix (Fin n) (Fin r) F × ℕ :=
  build H L e rows n (fun i (y : Fin n → F) ↦ y i) (fun _ _ ↦ 0)

/-- **Enumeration of all candidate coefficient rows.**
Given a numerical order $\mathrm{Fin}(q)\simeq F$ of a finite field, enumerate its $r$-tuples by
their base-$q$ indices. This is a list of single rows, independent of the output length.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise's construction indexes codes by coefficient matrices.
Here a numbering of the q field elements gives a base-q enumeration of all q^r individual rows,
not of complete matrices. -/
@[expose] def roster {q : ℕ} (ord : Fin q ≃ F) (r : ℕ) : List (Fin r → F) :=
  List.ofFn fun v : Fin (q ^ r) ↦ fun j ↦ ord (finFunctionFinEquiv.symm v j)

omit [Fintype F] [DecidableEq F] [Field F] in
private lemma roster_mem {q : ℕ} (ord : Fin q ≃ F) (a : Fin r → F) : a ∈ roster ord r := by
  apply List.mem_ofFn.mpr
  refine ⟨finFunctionFinEquiv (fun j ↦ ord.symm (a j)), ?_⟩; simp

/-- **Number of potential evaluations.**
Over a field of $q$ elements with a supplied numbering, an $n$ by $r$ greedy matrix charges
exactly $nq^r$ evaluations: one score for each candidate row at each position. A score sums over
all $q^n$ centers and all $L$-subsets of ordinary messages. This is an enumeration count, not a
machine-time bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise asks for a q^{O(kL+n)} time bound. Here the verified count is nq^r row scores; each score still ranges over centers and L-subsets, so this count is not a bit-runtime bound. -/
theorem evaluations {q : ℕ} (ord : Fin q ≃ F) (H : M → Fin r → F) (n e L : ℕ) :
    (greedy H n e L (roster ord r)).2 = n * q ^ r := by
  suffices h : ∀ (k : ℕ) (z : Fin k → (Fin n → F) → F) p,
      (build H L e (roster ord r) k z p).2 = k * q ^ r by apply h
  intro k; induction k with
  | zero => intros; simp [build]
  | succ k ih =>
    intro z p; rw [build]; simp only [roster, List.length_ofFn, Nat.succ_mul, Nat.add_comm]
    congr 1; apply ih

/-- **Pseudolinear word selected by a matrix.**
A nonzero message index $m$ names a feature column $H_m$ of dimension $r$ over $F$. The chosen
$n$-row matrix sends it to $AH_m$; the extra index `none` names the zero message and always
produces the zero word. Lists count messages, even when encoded words coincide.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise describes a parity-check column for each nonzero message and a zero column for zero.
Here the supplied features are multiplied by the chosen matrix and a separate zero index always
encodes to zero; lists count indices. -/
@[expose] def output {n : ℕ} (H : M → Fin r → F) (A : Matrix (Fin n) (Fin r) F) :
    Option M → Fin n → F
  | none => 0
  | some m => A *ᵥ H m

private lemma start_value (F : Type*) [Fintype F] (L e n : ℕ) :
    score (Y := Fin n → F) (M := M) F L e n (fun _ _ ↦ 0) =
    Fintype.card F ^ n * ((Fintype.card M).choose L * volume (Fintype.card F) e n 0 ^ L) := by
  unfold score
  have hh (s : Finset M) (hs : s ∈ univ.powersetCard L) :
      (∏ _m ∈ s, volume (Fintype.card F) e n 0) = volume (Fintype.card F) e n 0 ^ L := by
    simp [(mem_powersetCard.mp hs).2]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  rw [sum_congr rfl hh]; simp

/-- **Zero bad witnesses at the finite counting threshold.**
Let $F$ be a finite field of size $q$. Let $M$ index ordinary messages, with independent feature
vectors on each $L$-subset in $F^r$. For any complete candidate-row roster, if
$q^n\binom{|M|}{L}V^L<q^{Ln}$, where $V$ is the number of words of $F^n$ within Hamming distance
$e$ of the zero word, the greedy matrix has no center
with $L$ ordinary messages in its ball. Distances are for the actual matrix map.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise asks for derandomization at the stated asymptotic rate.
Here, with L-wise independent feature columns in the linear-algebra sense, the strict finite
inequality q^n binom(|M|,L)V^L<q^(Ln) rules out every L-subset of ordinary messages in a single
radius-e ball of volume V. -/
theorem ordinary_lists (H : M → Fin r → F) (n e L : ℕ) (rows : List (Fin r → F))
    (hrows : ∀ a, a ∈ rows) (hi : ∀ S : Finset M, S.card = L →
      LinearIndependent F (fun i : S ↦ H i.val))
    (ht : Fintype.card F ^ n *
        ((Fintype.card M).choose L * (Hamming.ball (0 : Fin n → F) e).card ^ L) <
      Fintype.card F ^ (L * n)) (y : Fin n → F) :
    (univ.filter fun m ↦ hammingDist y (output H (greedy H n e L rows).1 (some m)) ≤ e).card <
      L := by
  classical
  rw [← volume_ball e (0 : Fin n → F)] at ht
  let A := (greedy H n e L rows).1
  let d (y : Fin n → F) (m : M) := hammingDist y (output H A (some m))
  have h := build_bound H L e hi rows hrows n (fun i (y : Fin n → F) ↦ y i) (fun _ _ ↦ 0)
  have he (y : Fin n → F) (m : M) : ∑ i, miss (H m ⬝ᵥ A i) (y i) = d y m := by
    apply Eq.trans _ (sum_boole (R := ℕ) (fun i ↦ y i ≠ A i ⬝ᵥ H m) univ)
    apply sum_congr rfl; intro i _; rw [dotProduct_comm (H m)]
    by_cases he : y i = A i ⬝ᵥ H m <;> simp [miss, he, Ne.symm]
  dsimp only at h
  have hA : (build H L e rows n (fun i (y : Fin n → F) ↦ y i) (fun _ _ ↦ 0)).1 = A := rfl
  rw [hA] at h
  simp only [Nat.zero_add, he, start_value, ← pow_mul] at h
  have hz : score F L e 0 d = 0 := by
    by_contra! hpos
    have hle := Nat.mul_le_mul_left (Fintype.card F ^ (L * n)) (Nat.one_le_iff_ne_zero.mpr hpos)
    rw [Nat.mul_one] at hle
    exact (not_lt_of_ge (hle.trans h)) ht
  let good := univ.filter (fun m ↦ d y m ≤ e)
  change good.card < L
  by_contra! hlarge
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hlarge
  have hP : ∏ m ∈ S, volume (Fintype.card F) e 0 (d y m) = 1 := prod_eq_one fun m hm ↦
    ite_eq_left ((mem_filter.mp (hS hm)).2)
  have hS' : S ∈ univ.powersetCard L := mem_powersetCard.mpr ⟨subset_univ _, hc⟩
  have hy := single_le_sum (f := fun S : Finset M ↦ ∏ m ∈ S, volume (Fintype.card F) e 0 (d y m))
    (fun _ _ ↦ Nat.zero_le _) hS'
  have hall := single_le_sum (f := fun z ↦ ∑ S ∈ (univ : Finset M).powersetCard L,
    ∏ m ∈ S, volume (Fintype.card F) e 0 (d z m)) (fun _ _ ↦ Nat.zero_le _) (mem_univ y)
  have hle : 1 ≤ score F L e 0 d := hP ▸ hy.trans hall
  omega

/-- **All centers have short lists including the distinguished zero.**
Over a numbered finite field $F$ of size $q$, construct the $n$-row greedy matrix from $r$-symbol
features independent on each $L$-subset of ordinary messages. If the initial count
$q^n\binom{|M|}{L}V^L$ is strictly below $q^{Ln}$, every radius-$e$ list contains at most $L$
message indices, including the extra zero message. Here $V$ is the cardinality of a radius-$e$
Hamming ball. The theorem claims only that the threshold suffices.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(4), p. 154; The exercise asks for a pseudolinear code with list cap L.
Here the finite potential bound excludes L ordinary messages at any center, leaving room for the
distinguished zero message. -/
theorem list_bound {q : ℕ} (ord : Fin q ≃ F) (H : M → Fin r → F) (n e L : ℕ)
    (hi : ∀ S : Finset M, S.card = L → LinearIndependent F (fun i : S ↦ H i.val))
    (ht : q ^ n * ((Fintype.card M).choose L * (Hamming.ball (0 : Fin n → F) e).card ^ L) <
      q ^ (L * n))
    (y : Fin n → F) :
    (univ.filter fun m ↦ hammingDist y (output H (greedy H n e L (roster ord r)).1 m) ≤ e).card ≤
      L := by
  classical
  let A := (greedy H n e L (roster ord r)).1
  let good := univ.filter fun m ↦ hammingDist y (output H A (some m)) ≤ e
  have hq : Fintype.card F = q := by simpa using Fintype.card_congr ord.symm
  have hh : good.card < L := ordinary_lists H n e L _ (roster_mem ord) hi (by
    rw [hq]; exact ht) y
  have sub : (univ.filter fun m ↦ hammingDist y (output H A m) ≤ e) ⊆
      insert none (good.image some) := by
    intro m hm; cases m with
    | none => exact mem_insert_self ..
    | some v => exact mem_insert_of_mem (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm).2⟩))
  have hh' : (good.image some).card ≤ good.card := card_image_le
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))

end InformationTheory.GreedyPseudolinear
