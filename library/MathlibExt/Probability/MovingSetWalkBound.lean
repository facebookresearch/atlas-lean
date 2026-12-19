/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Moving targets for time-inhomogeneous expander walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 and Claims 4.20–4.21, pp. 93–97. The source gives a fixed-set hitting bound for
one regular walk. The rectangular norm estimate and survival bound along time-varying kernels and
masks are local extensions, with the exact uniform-start path law tracked here.
-/

public section

namespace MathlibExt.Probability.MovingSetWalk

open Finset Matrix MathlibExt.Combinatorics.SpectralExpander

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev mask (B : Finset V) (x : V → ℝ) (i : V) := if i ∈ B then x i else 0
private noncomputable abbrev size (x : V → ℝ) := Real.sqrt (x ⬝ᵥ x)
private noncomputable abbrev density (B : Finset V) := (B.card : ℝ) / Fintype.card V

omit [DecidableEq V] in
private lemma sqSize (x : V → ℝ) : size x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

omit [DecidableEq V] in
private lemma tri (x y : V → ℝ) : size (x + y) ≤ size x + size y := by
  have norm (z : V → ℝ) : ‖WithLp.toLp 2 z‖ = size z := by
    rw [EuclideanSpace.norm_eq]; simp [size, dotProduct, Real.norm_eq_abs, sq]
  rw [← norm, ← norm, ← norm, WithLp.toLp_add]; exact norm_add_le ..

private lemma mask_le (B : Finset V) (x : V → ℝ) : size (mask B x) ≤ size x := by
  apply Real.sqrt_le_sqrt; apply sum_le_sum; intro i _; by_cases h : i ∈ B
  · simp [mask, h]
  · simp [mask, h, mul_self_nonneg]

private lemma const_size (B : Finset V) (a : ℝ) :
    size (mask B (fun _ ↦ a)) = √(B.card : ℝ) * |a| := by
  have eq : (mask B (fun _ ↦ a)) ⬝ᵥ (mask B (fun _ ↦ a)) = B.card * a ^ 2 := by
    simp [dotProduct, mask, ite_mul, mul_ite, sum_ite_mem, sq]
  simp only [size, eq, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]

private lemma mass_bound (B : Finset V) (x : V → ℝ) :
    |∑ i, mask B x i| ≤ √(B.card : ℝ) * size x := by
  let u := mask B (fun _ ↦ (1 : ℝ))
  have e : (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ u x
  have eq : ∑ i, mask B x i = u ⬝ᵥ x := by simp [u, mask, dotProduct, ite_mul]
  rw [eq]; apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sqSize]
  simpa [u, mask, dotProduct, ite_mul] using e

omit [DecidableEq V] in
private lemma pyth (z : V → ℝ) (hz : ∑ i, z i = 0) (a : ℝ) :
    (fun i ↦ z i + a) ⬝ᵥ (fun i ↦ z i + a) = z ⬝ᵥ z + Fintype.card V * a ^ 2 := by
  have eq i : (z i + a) * (z i + a) = z i * z i + 2 * a * z i + a ^ 2 := by ring
  simp only [dotProduct, eq, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, sum_const,
    card_univ, nsmul_eq_mul]

-- The norm of P − (1−λ)J is at most λ on the entire space, without dividing by λ.
private lemma remainder [Nonempty V] (P : Matrix V V ℝ) (hp : P ∈ doublyStochastic ℝ V)
    {l : ℝ} (hl : 0 ≤ l) (bound : IsSpectralBound P l) (x : V → ℝ) :
    let a := (∑ i, x i) / Fintype.card V
    size (fun i ↦ (P *ᵥ x) i - (1 - l) * a) ≤ l * size x := by
  intro a; let z i := x i - a
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hmean : (Fintype.card V : ℝ) * a = ∑ i, x i := by dsimp [a]; field_simp
  have hz : ∑ i, z i = 0 := by simp [z, sum_sub_distrib, hmean]
  have hPz := (sum_mulVec_of_mem_doublyStochastic (x := z) hp).trans hz
  have px i : (P *ᵥ z) i = (P *ᵥ x) i - a := by
    simp [mulVec, dotProduct, z, mul_sub, sum_sub_distrib, ← sum_mul,
      sum_row_of_mem_doublyStochastic hp]
  have xeq : (fun i ↦ z i + a) = x := funext fun i ↦ sub_add_cancel ..
  have hxx := pyth z hz a; rw [xeq] at hxx
  have re : (fun i ↦ (P *ᵥ x) i - (1 - l) * a) = fun i ↦ (P *ᵥ z) i + l * a := by
    funext i; rw [px]; ring
  rw [re]; apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hl (Real.sqrt_nonneg _))).mp
  rw [sqSize, mul_pow, sqSize, pyth _ hPz, hxx]; nlinarith only [bound z hz]

omit [DecidableEq V] in
private lemma roots [Nonempty V] (B C : Finset V) :
    √(density B * density C) = √(B.card : ℝ) * √(C.card : ℝ) / Fintype.card V := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  simp only [density, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hn.le),
    Real.sqrt_div (Nat.cast_nonneg _)]; rw [div_mul_div_comm, Real.mul_self_sqrt hn.le]

/-- **Rectangular compression of one directed walk step.** On a finite nonempty vertex set with
decidable equality, let a normalized real doubly stochastic row kernel $P$ have centered
Euclidean contraction bound $0\le λ\le1$. For any two vertex sets $B,C$ and any signed real
observable, mask its input to $C$ and its output to $B$. The resulting Euclidean norm is at
most $λ+(1-λ)\sqrt{μ_Bμ_C}$ times the input norm, with uniform densities $μ_S=|S|/N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.21 p. 97 treats the same mask on both sides. Here the masks need not coincide and
the centered split also covers $λ=0$ and $λ=1$. -/
theorem rectangular [Nonempty V] (P : Matrix V V ℝ) (hp : P ∈ doublyStochastic ℝ V)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (bound : IsSpectralBound P l) (B C : Finset V) (x : V → ℝ) :
    let cut (D : Finset V) (v : V → ℝ) (i : V) := if i ∈ D then v i else 0
    let norm (v : V → ℝ) := Real.sqrt (v ⬝ᵥ v)
    norm (cut B (P *ᵥ cut C x)) ≤
      (l + (1 - l) * √(((B.card : ℝ) / Fintype.card V) * ((C.card : ℝ) / Fintype.card V))) *
        norm x := by
  intro cut norm; let v := mask C x; let a := (∑ i, v i) / (Fintype.card V : ℝ)
  let z i := (P *ᵥ v) i - (1 - l) * a
  have eq : mask B (P *ᵥ v) = mask B (fun _ ↦ (1 - l) * a) + mask B z := by
    funext i; by_cases h : i ∈ B <;> simp [mask, z, h]
  change size (mask B (P *ᵥ v)) ≤ (l + (1 - l) * √(density B * density C)) * size x
  rw [eq, roots]; apply (tri ..).trans; rw [const_size, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
  have hr := (mask_le B z).trans ((remainder P hp hl bound v).trans
    (mul_le_mul_of_nonneg_left (mask_le C x) hl))
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hm := div_le_div_of_nonneg_right (mass_bound C x) hn
  have ha : |a| ≤ √(C.card : ℝ) * size x / Fintype.card V := by
    simpa only [a, v, abs_div, abs_of_nonneg hn] using hm
  have h := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (Real.sqrt_nonneg (B.card : ℝ)) (sub_nonneg.mpr hu))
  rw [← mul_assoc]; exact (add_le_add h hr).trans_eq (by ring)

variable (P : ℕ → Matrix V V ℝ) (B : ℕ → Finset V)

/-- **Weight of a path satisfying the moving masks.** For a finite state space with decidable
equality, let $P_i$ be the real row transition kernels and $B_i$ the permitted sets. For a
path of $n$ steps starting at time $k$, keep the product of its $n$ transition entries if it
visits all $n+1$ prescribed sets, including the endpoints, and give it weight zero otherwise.
The uniform-start probability on a nonempty state space sums these weights and divides by $N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 p. 93 and Claim 4.20 p. 96 use one fixed set and kernel. This weighted event
allows the sets and transition kernels to vary with time. -/
@[expose] noncomputable def pathMass (k n : ℕ) (w : Fin (n + 1) → V) : ℝ :=
  if ∀ i : Fin (n + 1), w i ∈ B (k + i) then
    ∏ i : Fin n, P (k + i) (w i.castSucc) (w i.succ) else 0

omit [DecidableEq V] in
private lemma splitSum {n : ℕ} (F : (Fin (n + 1) → V) → ℝ) :
    ∑ w, F w = ∑ x, ∑ v : Fin n → V, F (Fin.cons x v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl

omit [Fintype V] in
private lemma prepend (k n : ℕ) (x : V) (v : Fin (n + 1) → V) :
    pathMass P B k (n + 1) (Fin.cons x v) =
      if x ∈ B k then P k x (v 0) * pathMass P B (k + 1) n v else 0 := by
  simp only [pathMass, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
    Fin.val_succ, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ, Nat.add_right_comm,
    Nat.add_assoc]; split_ifs <;> simp_all

private noncomputable abbrev back (k n : ℕ) (x : V) :=
  ∑ v : Fin n → V, pathMass P B k n (Fin.cons x v)

private lemma base (k : ℕ) : back P B k 0 = mask (B k) (fun _ ↦ 1) := by
  funext x; simp [back, pathMass, mask, Fin.forall_fin_one]

private lemma step (k n : ℕ) : back P B k (n + 1) = mask (B k) (P k *ᵥ back P B (k + 1) n) := by
  funext x; unfold back; rw [splitSum]; simp_rw [prepend]
  by_cases h : x ∈ B k <;> simp [h, mask, mulVec, dotProduct, ← mul_sum]

private lemma supported (k n : ℕ) : mask (B k) (back P B k n) = back P B k n := by
  cases n with
  | zero => rw [base]; funext x; simp [mask]
  | succ n => rw [step]; funext x; by_cases h : x ∈ B k <;> simp [mask, h]

/-- **The unmasked path law has total mass one.** For any finite nonempty vertex type with
decidable equality, any time-dependent sequence of real doubly stochastic row kernels, and
any starting time and horizon, the uniform-start sum of all unmasked path weights is one.
Each masked weight is nonnegative and is zero unless the path satisfies the moving masks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93, starts uniformly. The path-mass normalization here uses possibly
different kernels for successive transitions. -/
theorem law [Nonempty V] (hp : ∀ k, P k ∈ doublyStochastic ℝ V) (k n : ℕ) :
    (∀ w, 0 ≤ pathMass P B k n w) ∧
      (∑ w, pathMass P (fun _ ↦ univ) k n w) / Fintype.card V = 1 := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · unfold pathMass; split <;> first | exact prod_nonneg fun i _ ↦ (hp _).1 _ _ | rfl
  have full (t j : ℕ) : back P (fun _ ↦ univ) j t = 1 := by
    induction t generalizing j with
    | zero => rw [base]; funext x; simp [mask]
    | succ t ih => rw [step, ih, mulVec_one_of_mem_doublyStochastic (hp j)]; funext x; simp [mask]
  rw [splitSum]; change (∑ x, back P (fun _ ↦ univ) k n x) / _ = _
  rw [full]; simp [Fintype.card_ne_zero]

/-- **Survival probability through moving targets for changing kernels.** On a finite nonempty
state space of size $N$ with decidable equality, take any sequence of doubly stochastic real
row kernels $P_i$, any target sets $B_i$ (empty and full allowed), and contraction bounds
$0\le λ_i\le1$ on centered real observables. Start uniformly at time zero. The probability of
meeting all masks at times $0,\ldots,n$ is at most $\sqrt{μ_0μ_n}$ times the product over
steps $i<n$ of $λ_i+(1-λ_i)\sqrt{μ_iμ_{i+1}}$, where $μ_i=|B_i|/N$. The zero-step case
includes just the first mask. Neither symmetry nor commutation of the kernels is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 p. 93 and Claim 4.21 p. 97 treat one fixed mask and kernel. The rectangular
factors, moving sequence and endpoint prefactor in this explicit path-law bound are derived here.
-/
theorem survival [Nonempty V] (hp : ∀ k, P k ∈ doublyStochastic ℝ V) (l : ℕ → ℝ)
    (hl : ∀ k, 0 ≤ l k) (hu : ∀ k, l k ≤ 1) (hc : ∀ k, IsSpectralBound (P k) (l k)) (n : ℕ) :
    let μ (i : ℕ) := ((B i).card : ℝ) / Fintype.card V
    (∑ w, pathMass P B 0 n w) / Fintype.card V ≤ √(μ 0 * μ n) *
      ∏ i ∈ range n, (l i + (1 - l i) * √(μ i * μ (i + 1))) := by
  intro μ; let a i := l i + (1 - l i) * √(μ i * μ (i + 1))
  have pos i : 0 ≤ a i :=
    add_nonneg (hl _) (mul_nonneg (sub_nonneg.mpr (hu _)) (Real.sqrt_nonneg _))
  have est (t k : ℕ) : size (back P B k t) ≤
      √((B (k + t)).card : ℝ) * ∏ j ∈ range t, a (k + j) := by
    induction t generalizing k with
    | zero => simp [base, const_size]
    | succ t ih =>
      have h := rectangular (P k) (hp k) (hl k) (hu k) (hc k) (B k) (B (k + 1)) (back P B (k + 1) t)
      change size (mask _ (P k *ᵥ mask _ _)) ≤ a k * _ at h
      rw [supported, ← step] at h
      apply h.trans ((mul_le_mul_of_nonneg_left (ih (k + 1)) (pos k)).trans_eq ?_)
      rw [prod_range_succ']; simp only [Nat.add_zero, Nat.add_right_comm k 1, Nat.add_assoc]; ring
  rw [splitSum]; change (∑ x, back P B 0 n x) / _ ≤ _
  have m := mass_bound (B 0) (back P B 0 n); rw [supported] at m
  have t := mul_le_mul_of_nonneg_left (est n 0) (Real.sqrt_nonneg ((B 0).card : ℝ))
  have h := (le_abs_self _).trans (m.trans t)
  simp only [Nat.zero_add] at h
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  apply (div_le_div_of_nonneg_right h hn).trans_eq
  change _ = √(density (B 0) * density (B n)) * ∏ j ∈ range n, a j
  rw [roots]; ring

/-- **Exact mass for targets with constant one-step success.** On a nonempty finite state
space with decidable equality, suppose each row belonging to $B_k$ sends exactly $p_k$ mass
into $B_{k+1}$. Then the uniform-start surviving mass is $μ_0\prod_{i<n}p_i$. For stochastic
kernels this is an event probability, but the identity does not require positivity. It
includes empty masks and time-dependent kernels and does not assert independence of visits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 p. 93 is an upper bound; this exact criterion for varying masks is proved here
and supplies equality examples. -/
theorem exact_flow (p : ℕ → ℝ)
    (flow : ∀ k, ∀ i ∈ B k, ∑ j ∈ B (k + 1), P k i j = p k) (n : ℕ) :
    (∑ w, pathMass P B 0 n w) / Fintype.card V =
      ((B 0).card / (Fintype.card V : ℝ)) * ∏ j ∈ range n, p j := by
  have e (k t : ℕ) : back P B k t = mask (B k) (fun _ ↦ ∏ j ∈ range t, p (k + j)) := by
    induction t generalizing k with
    | zero => simp [base]
    | succ t ih =>
      rw [step, ih, prod_range_succ']; funext x; by_cases h : x ∈ B k
      · simp only [mask, h, ite_true, mulVec, dotProduct, mul_ite, mul_zero, sum_ite_mem,
          univ_inter, ← sum_mul, flow k x h, Nat.add_zero, Nat.add_right_comm k 1, Nat.add_assoc]
        ring
      · simp [mask, h]
  rw [splitSum]; change (∑ x, back P B 0 n x) / _ = _
  rw [e]; simp [mask, sum_ite_mem]; ring

/-- **Independent uniform resets attain the product of all densities.** For finite nonempty
vertices with decidable equality, use transition probability $1/N$ from any vertex to every
vertex. Starting uniformly, the exact survival mass through $B_0,\ldots,B_n$ is their product
of densities, without a restriction on overlaps, empty masks, or consecutive sizes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 p. 93 treats one repeated set. Here the complete-reset case checks the
distinct-mask formula at zero centered contraction. -/
theorem uniform_reset (n : ℕ) :
    let Q (_ : ℕ) : Matrix V V ℝ := fun _ _ ↦ (Fintype.card V : ℝ)⁻¹
    (∑ w, pathMass Q B 0 n w) / Fintype.card V = ∏ j ∈ range (n + 1),
      ((B j).card : ℝ) / Fintype.card V := by
  intro Q; rw [prod_range_succ']; rw [mul_comm]
  apply exact_flow Q B (fun j ↦ density (B (j + 1))) _ n
  intro k i _; simp [Q, density, div_eq_mul_inv]

/-- **Rectangular survival is sharp at zero contraction.** For finite nonempty states with
decidable equality, uniform resets and arbitrary moving sets, the endpoint square root times
the product of the rectangular square roots is the exact path probability. No density needs
to be positive: consecutive square roots telescope by multiplication rather than division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Claim 4.21 p. 97 bounds a single repeated mask. The rectangular equality with unequal
densities at successive times is verified here. -/
theorem reset_sharp (n : ℕ) :
    let μ (i : ℕ) := ((B i).card : ℝ) / Fintype.card V
    let Q (_ : ℕ) : Matrix V V ℝ := fun _ _ ↦ (Fintype.card V : ℝ)⁻¹
    (∑ w, pathMass Q B 0 n w) / Fintype.card V = √(μ 0 * μ n) *
      ∏ i ∈ range n, √(μ i * μ (i + 1)) := by
  intro μ Q; rw [uniform_reset]
  change (∏ j ∈ range (n + 1), μ j) = _
  have hn i : 0 ≤ μ i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp_rw [Real.sqrt_mul (hn _)]
  induction n with
  | zero => simp [Real.mul_self_sqrt (hn _)]
  | succ n ih =>
    rw [prod_range_succ, ih, prod_range_succ]
    conv_lhs => rw [← Real.sq_sqrt (hn (n + 1))]
    ring

/-- **Static specialization retaining the first mask.** On a finite nonempty state space with
decidable equality, one fixed doubly stochastic kernel with centered contraction $0\le λ\le1$
and one set of density $μ$ give a uniform-start survival bound $μ[λ+(1-λ)μ]^n$ over $n$ steps
($n+1$ samples). This explicitly retains the exact probability $μ$ of starting inside the set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17 p. 93 states $[μ+λ(1-μ)]^{n+1}$ in this indexing. Here the initial factor is
$μ$, which improves that factor if $μ<1$ and $λ>0$. -/
theorem fixed [Nonempty V] (Q : Matrix V V ℝ) (S : Finset V) {l : ℝ} (hp : Q ∈ doublyStochastic ℝ V)
    (hl : 0 ≤ l) (hu : l ≤ 1) (h : IsSpectralBound Q l) (n : ℕ) :
    let μ := (S.card : ℝ) / Fintype.card V
    (∑ w, pathMass (fun _ ↦ Q) (fun _ ↦ S) 0 n w) / Fintype.card V ≤ μ * (l + (1 - l) * μ) ^ n := by
  intro μ
  have hn := div_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (Nat.cast_nonneg (Fintype.card V))
  simpa only [Real.sqrt_mul_self hn,
    prod_const, card_range] using survival (fun _ ↦ Q) (fun _ ↦ S) (fun _ ↦ hp) (fun _ ↦ l)
      (fun _ ↦ hl) (fun _ ↦ hu) (fun _ ↦ h) n

end MathlibExt.Probability.MovingSetWalk
