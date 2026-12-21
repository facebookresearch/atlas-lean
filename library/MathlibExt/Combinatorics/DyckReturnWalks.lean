/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Dyck excursions in a regular labeled walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123. The exercise asks for averaged Catalan return and spectral
moment bounds. The injective label encoding, per-start strengthening, and finite trace obstruction
are proved here. The asymptotic assertion of part (3) is not claimed.
-/

public section

namespace MathlibExt.Combinatorics.RotationMap.DyckReturn

open Finset Matrix DyckStep

variable {V K : Type*} (G : RotationMap V K)

/-- **Endpoint of a sequence of outgoing labels.**
Starting at $v$ in an undirected labeled rotation, follow the listed labels in order; the
empty word stays at $v$. Distinct label words need not have distinct vertex trajectories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, uses return probabilities. Here endpoints of deterministic label
words are defined before averaging. -/
@[expose] def endpoint (v : V) : List K → V
  | [] => v
  | a :: as => endpoint (G.rot (v, a)).1 as

variable [DecidableEq K]

/-- **Emit label instructions with a pending reverse-label stack.**
Given reference label, current vertex, stack, parentheses and outward colors, a push swaps the
reference with the top before rotating. A pop follows the saved inverse label. The computation
stops on an unmatched pop or a push without a color; a valid complete input needs neither case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, asks for a return-probability bound. This finite encoder with
explicit reverse labels is constructed here. -/
@[expose] def emit (r : K) (v : V) (stk : List K) : List DyckStep → List K → List K
  | [], _ => []
  | U :: ss, c :: cs =>
    let a := Equiv.swap r (stk.head?.getD r) c
    let p := G.rot (v, a)
    a :: emit r p.1 (p.2 :: stk) ss cs
  | D :: ss, cs => match stk with
    | [] => []
    | a :: st => a :: emit r (G.rot (v, a)).1 st ss cs
  | U :: _, [] => []

private def parse (r : K) (v : V) (stk : List K) : List K → List DyckStep × List K
  | [] => ([], [])
  | a :: as =>
    let p := G.rot (v, a)
    if stk.head? = some a then
      let t := parse r p.1 stk.tail as
      (D :: t.1, t.2)
    else
      let t := parse r p.1 (p.2 :: stk) as
      (U :: t.1, Equiv.swap r (stk.head?.getD r) a :: t.2)

private lemma spec (r : K) (ss : List DyckStep) (cs stk : List K) (v : V)
    (bal : ss.count D = stk.length + ss.count U)
    (valid : ∀ i, (ss.take i).count D ≤ stk.length + (ss.take i).count U)
    (siz : cs.length = ss.count U)
    (ok : (∀ c ∈ cs, c ≠ r) ∨ (stk = [] ∧ ∀ c ∈ cs.tail, c ≠ r)) :
    let w := emit G r v stk ss cs
    w.length = ss.length ∧ endpoint G v w = endpoint G v stk ∧ parse G r v stk w = (ss, cs) := by
  induction ss generalizing cs stk v with
  | nil =>
    simp at bal siz; subst cs
    have := List.length_eq_zero_iff.mp bal.symm; subst stk; simp [emit, endpoint, parse]
  | cons step ss ih =>
    cases step with
    | U =>
      cases cs with
      | nil => simp at siz
      | cons c cs =>
        let a := Equiv.swap r (stk.head?.getD r) c
        let p := G.rot (v, a)
        have fresh : stk.head? ≠ some a := by
          cases stk with
          | nil => simp
          | cons k ks =>
            have hcr : c ≠ r := (ok.resolve_right (by simp)) _ (by simp)
            simpa [a, eq_comm (a := k), Equiv.swap_apply_eq_iff] using hcr
        have tailok : ∀ k ∈ cs, k ≠ r := by
          rcases ok with h | ⟨_, h⟩
          · exact fun k hk ↦ h k (by simp [hk])
          · exact h
        have hz := ih cs (p.2 :: stk) p.1 (by simp_all; omega)
          (fun i ↦ by have h := valid (i + 1); simp_all; omega)
          (by simpa using siz) (.inl tailok)
        obtain ⟨hl, he, hdec⟩ := hz
        have back : G.rot (p.1, p.2) = (v, a) := G.rot_rot _
        change (a :: _).length = _ ∧ endpoint G p.1 _ = _ ∧ parse G r v stk (a :: _) = _
        simp only [List.length_cons, hl, he, endpoint, back, parse, fresh, ite_false,
          hdec, Equiv.swap_apply_self, a, p, and_self]
    | D =>
      cases stk with
      | nil => have h := valid 1; simp at h
      | cons k ks =>
        have tailok := ok.resolve_right (by simp)
        have hz := ih cs ks (G.rot (v, k)).1 (by simp_all; omega)
          (fun i ↦ by have h := valid (i + 1); simp_all; omega)
          (by simpa using siz) (.inl tailok)
        obtain ⟨hl, he, hdec⟩ := hz
        simp [emit, parse, endpoint, hl, he, hdec]

/-- **Return word driven by a Dyck path and outward colors.**
Given a fixed start $v$, a reference label $r$ with decidable label equality, a Dyck word $p$
with $h$ openings and $h$ colors in opening order, emit one actual label per step. At a push
swap $r$ with the pending reverse label (identity at empty stack); at a pop emit the pending
reverse label. For the injective family below, all colors except possibly the first avoid $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, asks for a Catalan lower bound. The reverse-label stack and color
permutation are the explicit encoding used here. -/
@[expose] def excursion (r : K) (v : V) (p : DyckWord) (colors : Fin p.semilength → K) : List K :=
  emit G r v [] p.toList (List.ofFn colors)

private lemma excursion_spec (r : K) (v : V) (p : DyckWord) (c : Fin p.semilength → K)
    (hc : ∀ k ∈ (List.ofFn c).tail, k ≠ r) :
    let w := excursion G r v p c
    w.length = 2 * p.semilength ∧ endpoint G v w = v ∧
      parse G r v [] w = (p.toList, List.ofFn c) := by
  simpa only [excursion, DyckWord.two_mul_semilength_eq_length, endpoint] using
    spec G r p.toList (List.ofFn c) [] v (by simp [p.count_U_eq_count_D])
      (by simpa using p.count_D_le_count_U) (by rw [List.length_ofFn]; rfl) (.inr ⟨rfl, hc⟩)

/-- **Faithful Dyck encoding at a fixed vertex.**
For any rotation, fixed start, and reference label $r$ with decidable label equality, suppose
both color lists avoid $r$ after the first entry. Equal emitted labels force equal Dyck shapes
and equal outward color lists, regardless of coincidences of vertices in the projected walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, asks for the count. This is the injectivity of our fixed-start
stack encoding, not an injectivity assertion about vertices. -/
theorem excursion_injective (r : K) (v : V) (p q : DyckWord) (a : Fin p.semilength → K)
    (b : Fin q.semilength → K) (ha : ∀ k ∈ (List.ofFn a).tail, k ≠ r)
    (hb : ∀ k ∈ (List.ofFn b).tail, k ≠ r) (eq : excursion G r v p a = excursion G r v q b) :
    p = q ∧ List.ofFn a = List.ofFn b := by
  have e := congrArg (parse G r v []) eq
  rw [(excursion_spec G r v p a ha).2.2, (excursion_spec G r v q b hb).2.2] at e
  exact ⟨DyckWord.ext (congrArg Prod.fst e), congrArg Prod.snd e⟩

/-- **Closed label words of a specified length at a fixed vertex.**
In a rotation with finite label type and decidable vertex equality, enumerate every function
from $n$ step positions to labels once, retaining it exactly when its endpoint is its start $v$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, asks about a uniform-start walk. This finite enumeration keeps the
initial vertex fixed and counts labels with multiplicity. -/
@[expose] def returns [Fintype K] [DecidableEq V] (v : V) (n : ℕ) : Finset (Fin n → K) :=
  univ.filter fun w ↦ endpoint G v (List.ofFn w) = v

omit [DecidableEq K] in
private lemma inject_count [Fintype K] [DecidableEq V] (r : K) (v : V) (h : ℕ)
    {F : Type*} [Fintype F] (keys : F → Fin h → K) (hin : Function.Injective keys)
    (hk : ∀ f k, k ∈ (List.ofFn (keys f)).tail → k ≠ r) :
    catalan h * Fintype.card F ≤ (returns G v (2 * h)).card := by
  classical
  let W := {p : DyckWord // p.semilength = h}
  let pair (x : W × F) := emit G r v [] x.1.val.toList (List.ofFn (keys x.2))
  have ok (x : W × F) : (pair x).length = 2 * h ∧ endpoint G v (pair x) = v ∧
      parse G r v [] (pair x) = (x.1.val.toList, List.ofFn (keys x.2)) := by
    obtain ⟨⟨p, hp⟩, f⟩ := x; subst h
    exact excursion_spec G r v p (keys f) (hk f)
  let word (x : W × F) (i : Fin (2 * h)) := (pair x)[i.val]'(by rw [(ok x).1]; exact i.isLt)
  have hword (x : W × F) : List.ofFn (word x) = pair x := by
    apply List.ext_getElem <;> simp [word, (ok x).1]
  let enc (x : W × F) : ↥(returns G v (2 * h)) := ⟨word x, by simp [returns, hword, (ok x).2.1]⟩
  have inj : Function.Injective enc := by
    intro x y eq
    have hw := congrArg (fun z : ↥(returns G v (2 * h)) ↦ List.ofFn z.val) eq
    change List.ofFn (word x) = List.ofFn (word y) at hw
    rw [hword, hword] at hw
    have hh := congrArg (parse G r v []) hw; rw [(ok x).2.2, (ok y).2.2] at hh
    exact Prod.ext (Subtype.ext (DyckWord.ext (congrArg Prod.fst hh)))
      (hin (List.ofFn_inj.mp (congrArg Prod.snd hh)))
  simpa only [W, Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan, Fintype.card_coe]
    using Fintype.card_le_of_injective enc inj

omit [DecidableEq K] in
/-- **Catalan many labeled returns, with a full first choice.**
Let the finite label type have size $D>0$, with decidable label and vertex equality. For every
fixed vertex and $h+1$ pairs of steps, at least $C_{h+1}D(D-1)^h$ different label words return.
Here $C_j$ is the Catalan number. The first push has all $D$ choices; each other push uses at
least $D-1$. Distinct excursions remain distinct words even on loops or parallel edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1), p. 123, asks for the averaged lower bound with $(D-1)^{h+1}$. The stronger
first factor and fixed-start injection are proved here. -/
theorem catalan_returns [Fintype K] [Nonempty K] [DecidableEq V] (v : V) (h : ℕ) :
    catalan (h + 1) * (Fintype.card K * (Fintype.card K - 1) ^ h) ≤
      (returns G v (2 * (h + 1))).card := by
  classical
  let r : K := Classical.arbitrary K
  let T := {c : K // c ≠ r}
  let keys (x : K × (Fin h → T)) : Fin (h + 1) → K := Fin.cons x.1 (fun i ↦ (x.2 i).val)
  have hk (x : K × (Fin h → T)) : ∀ k ∈ (List.ofFn (keys x)).tail, k ≠ r := by
    simp only [keys, List.ofFn_cons, List.tail_cons, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩; exact (x.2 i).property
  have hin : Function.Injective keys := by
    rintro ⟨a, f⟩ ⟨b, g⟩ e
    exact Prod.ext (congrFun e 0) (funext fun i ↦ Subtype.ext (congrFun e i.succ))
  have ht : Fintype.card T = Fintype.card K - 1 := by
    rw [show Fintype.card T = _ from Fintype.card_subtype_compl (· = r)]; simp
  simpa [ht] using inject_count G r v (h + 1) keys hin hk

variable [Fintype V] [DecidableEq V] [Fintype K]

omit [DecidableEq K] in
private lemma pow_action (f : V → ℝ) (t : ℕ) (v : V) :
    (G.adjMatrix ^ t *ᵥ f) v = ∑ w : Fin t → K, f (endpoint G v (List.ofFn w)) := by
  induction t generalizing v with
  | zero => simp [endpoint]
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, G.adjMatrix_mulVec_apply,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ K)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _; rw [ih]
    apply sum_congr rfl; intro w _; simp [Fin.consEquiv, endpoint]

omit [DecidableEq K] in
/-- **A diagonal moment counts precisely the returning label sequences.**
For finite vertices and labels, decidable vertex equality, any initial vertex $v$ and length $t$,
the $v,v$ entry of the $t$th power of the multiplicity adjacency matrix is the number of
returning length-$t$ label words. This includes $t=0$ and does not require a positive degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123, relates averaged return probability to spectral moments. The
fixed-start unnormalized counting identity is proved here. -/
theorem diagonal_count (v : V) (t : ℕ) : (G.adjMatrix ^ t) v v = (returns G v t).card := by
  have h := pow_action G (Pi.single v 1) t v
  simpa only [mulVec_single_one, col_apply, Pi.single_apply, sum_boole, returns] using h

omit [DecidableEq K] in
private lemma diagonal_bound (v : V) (h : ℕ) (c : ℝ) (hc : G.IsNDLambdaGraph c) :
    let d : ℝ := Fintype.card K
    let n : ℝ := Fintype.card V
    n * (G.adjMatrix ^ (2 * h)) v v ≤ d ^ (2 * h) + (n - 1) * (d * c) ^ (2 * h) := by
  intro d n
  let A := G.adjMatrix
  have hn : 0 < n := by have : Nonempty V := ⟨v⟩; dsimp [n]; positivity
  have sym (k : ℕ) : (A ^ k)ᵀ = A ^ k := by rw [transpose_pow, G.adjMatrix_transpose]
  have reg (k : ℕ) : A ^ k *ᵥ (1 : V → ℝ) = d ^ k • (1 : V → ℝ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, G.adjMatrix_mulVec_one,
                         smul_smul, pow_succ]
  have cols (k : ℕ) (i : V) : ∑ j, (A ^ k) j i = d ^ k := by
    have he j := Matrix.IsSymm.apply (sym k) i j
    simpa only [he, mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] using
      congrFun (reg k) i
  have center (k : ℕ) (x : V → ℝ) (hx : ∑ i, x i = 0) : ∑ i, (A ^ k *ᵥ x) i = 0 := by
    simp only [mulVec, dotProduct]; rw [sum_comm]
    simp only [← sum_mul, cols, ← mul_sum, hx, mul_zero]
  have bound (k : ℕ) (x : V → ℝ) (hx : ∑ i, x i = 0) :
      (A ^ k *ᵥ x) ⬝ᵥ (A ^ k *ᵥ x) ≤ (d * c) ^ (2 * k) * (x ⬝ᵥ x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      have b := hc.2 (A ^ k *ᵥ x) (center k x hx)
      convert b.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg (d * c))) using 1
      rw [Nat.mul_succ, pow_add]; ring
  let δ : V → ℝ := Pi.single v 1
  let x (i : V) := δ i - n⁻¹
  have hs : ∑ i, x i = 0 := by
    simp only [x, δ, sum_sub_distrib, sum_pi_single', mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul]
    change 1 - n * n⁻¹ = 0; rw [mul_inv_cancel₀ hn.ne', sub_self]
  have norm (f : V → ℝ) (s : ℝ) : (∑ j, (f j - s) ^ 2) =
      ∑ j, (f j) ^ 2 - 2 * s * (∑ j, f j) + n * s ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]; dsimp [n]; ring
  have nx : x ⬝ᵥ x = 1 - n⁻¹ := by
    simp only [dotProduct, x, ← sq, norm]; simp [δ, Pi.single_apply]; field_simp; ring
  have mv : A ^ h *ᵥ x = fun i ↦ (A ^ h) i v - d ^ h * n⁻¹ := by
    have ex : x = Pi.single v 1 - n⁻¹ • (1 : V → ℝ) := by ext i; simp [x, δ]
    rw [ex]
    rw [mulVec_sub, mulVec_single_one, mulVec_smul, reg]; ext i; simp [mul_comm]
  have half : (∑ i, ((A ^ h) i v) ^ 2) = (A ^ (2 * h)) v v := by
    rw [two_mul, pow_add, Matrix.mul_apply]; apply sum_congr rfl; intro i _
    rw [← Matrix.IsSymm.apply (sym h) v i, sq]
  have hb := bound h x hs; rw [nx, mv] at hb
  simp only [dotProduct, ← sq, norm, cols, half] at hb
  field_simp at hb
  change n * (A ^ (2 * h)) v v ≤ _
  rw [show d ^ (2 * h) = (d ^ h) ^ 2 by rw [mul_comm, pow_mul]]
  nlinarith only [hb]

omit [DecidableEq K] in
/-- **Finite spectral upper bound on average returns.**
For an undirected rotation with $N>0$ finite vertices, $D>0$ labels and decidable vertex
equality, suppose $c\ge0$ bounds the normalized walk on real mean-zero vectors in Euclidean
norm. For any $h$, the trace of the normalized adjacency to power $2h$ is at most
$1+(N-1)c^{2h}$. The trace is $N$ times the return probability under a uniform start.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(2), p. 123, asks for this finite inequality with the optimal spectral
parameter. Here it holds for every supplied norm bound and is proved by powering centered point
masses, without needing a diagonalization. -/
theorem trace_return_bound [Nonempty V] [Nonempty K] (h : ℕ) {c : ℝ} (hc : G.IsNDLambdaGraph c) :
    (((Fintype.card K : ℝ)⁻¹ • G.adjMatrix) ^ (2 * h)).trace ≤
      1 + ((Fintype.card V : ℝ) - 1) * c ^ (2 * h) := by
  let d : ℝ := Fintype.card K
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hb := sum_le_sum (s := (univ : Finset V)) fun v _ ↦ diagonal_bound G v h c hc
  change (∑ i : V, n * (G.adjMatrix ^ (2 * h)) i i) ≤
    ∑ _ : V, (d ^ (2 * h) + (n - 1) * (d * c) ^ (2 * h)) at hb
  rw [← mul_sum] at hb; simp only [sum_const, card_univ, nsmul_eq_mul] at hb
  have hh := (mul_le_mul_iff_right₀ hn).mp hb
  rw [smul_pow, trace_smul, smul_eq_mul]; change d⁻¹ ^ _ * _ ≤ 1 + (n - 1) * _
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hd _)]; simpa only [Matrix.trace, Matrix.diag,
    mul_pow, mul_add, mul_one, mul_left_comm, mul_assoc] using hh

omit [DecidableEq K] in
/-- **Finite obstruction from Catalan returns.**
For a finite nonempty rotation graph of positive degree $D$, on $N$ vertices with decidable
vertex equality, any normalized mean-zero norm bound $c$ must satisfy
$N C_{h+1}D(D-1)^h \le D^{2h+2}+(N-1)(Dc)^{2h+2}$ for every natural $h$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.4(1)–(2), p. 123, asks for the two averaged bounds. Here the stronger first-label
factor gives this finite obstruction; no asymptotic limit or comparison map from an infinite tree
is asserted. -/
theorem finite_obstruction [Nonempty V] [Nonempty K] (h : ℕ) {c : ℝ} (hc : G.IsNDLambdaGraph c) :
    let d : ℝ := Fintype.card K
    let n : ℝ := Fintype.card V
    n * (catalan (h + 1) * (Fintype.card K * (Fintype.card K - 1) ^ h) : ℕ) ≤
      d ^ (2 * (h + 1)) + (n - 1) * (d * c) ^ (2 * (h + 1)) := by
  classical
  let v : V := Classical.arbitrary V
  have b := diagonal_bound G v (h + 1) c hc
  rw [diagonal_count] at b
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (catalan_returns G v h))
    (Nat.cast_nonneg _)) b

end MathlibExt.Combinatorics.RotationMap.DyckReturn
