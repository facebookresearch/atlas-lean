/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StothersDavieBound.CopyPacking
public import CSLibExt.Complexity.Algebraic.StothersDavieBound.Degeneration
import Mathlib.Algebra.BigOperators.Field

/-!
# Ratings of blocks of graded tensors

`Rating`, lower bounds on $10^9$ times the exponential of the cyclic value for every valuation with
`TensorValuation.MatMulBound`; graded tensors and their blocks, with ratings of the blocks with a
zero weight (`rating_slice_zero`); and `LaserTable`, tables of integers whose conditions `Covers`,
`Score` and `Result` give ratings of the blocks of a square from ratings of the blocks of the
tensor (`LaserTable.rating_sq_slice`) and of a whole graded tensor from ratings of its blocks
(`LaserTable.rating_whole`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.LaserMethod

open Real Filter Finset

universe u

noncomputable section

variable {F : Type u} [Field F] {A : NonzeroTensor F} {E : Type}

/-! ### Products of families -/

/-- The cyclic value of the product of a family is the sum of the cyclic values of its members. -/
private theorem cyclicValue_piTensor (p : TensorValuation F) {n : ℕ} (T : Fin n → NonzeroTensor F) :
    cyclicValue p (piTensor T) = ∑ i, cyclicValue p (T i) := by
  unfold cyclicValue
  rw [sum_add_distrib, sum_add_distrib, TensorValuation.v_piTensor, ← TensorValuation.v_piTensor p
    (fun i => cyclicShift (T i)),
    ← TensorValuation.v_piTensor p (fun i => cyclicShift (cyclicShift (T i)))]

/-! ### Block decompositions -/

/-- Tensors `part e` indexed by $E$, with coordinate maps into $A$ and labels
$x, y, z : E \to \mathbb{N}$ at most $8$, of constant sum $x + y + z$, such that $x$ and $y$
together determine $e$; and whenever $A$ has a nonzero coefficient at the images of coordinates
under the first map of $e$, the second map of $f$ and the third map of $g$, some $h$ has
$x(e) = x(h)$, $y(f) = y(h)$ and $z(g) = z(h)$. -/
private structure BlockDecomposition (A : NonzeroTensor F) (E : Type) where
  x : E → ℕ
  y : E → ℕ
  z : E → ℕ
  inj : ∀ e f, x e = x f → y e = y f → e = f
  tight : ∀ e f, x e + y e + z e = x f + y f + z f
  small : ∀ e, x e ≤ 8 ∧ y e ≤ 8 ∧ z e ≤ 8
  part : E → NonzeroTensor F
  emb : ∀ e, CoordinateMap (part e) A
  cross : ∀ e f g a b c, A.t ((emb e).x a) ((emb f).y b) ((emb g).z c) ≠ 0 →
    ∃ h, x e = x h ∧ y f = y h ∧ z g = z h

/-! ### Histograms and marginals -/

section Types
variable [Fintype E] [DecidableEq E] {n : ℕ}

/-- The histogram of a sequence $u$ of length $n$: at $e$, the number of $i$ with $u_i = e$, in
`Fin (n + 1)`. -/
private def histogram (u : Fin n → E) (e : E) : Fin (n + 1) :=
  ⟨Fintype.card {i // u i = e}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin n).le)⟩

omit [Fintype E] in
/-- If $u$ and $v$ have the same histogram, then $v_i = u_{\sigma(i)}$ for some permutation $\sigma$
and all $i$. -/
private theorem exists_perm_of_histogram_eq {u v : Fin n → E} (h : histogram u = histogram v) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, v i = u (σ i) := by
  let t (e : E) : {i // v i = e} ≃ {i // u i = e} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h.symm e))
  refine ⟨((Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight t)).trans
    (Equiv.sigmaFiberEquiv u), fun i => ?_⟩
  exact (t (v i) ⟨i, rfl⟩).property.symm

omit [Fintype E] in
/-- If $u$ and $v$ have the same histogram, then $\prod_i f(u_i) = \prod_i f(v_i)$. -/
private theorem prod_eq_of_histogram_eq {u v : Fin n → E} (h : histogram u = histogram v)
    (f : E → ℝ) :
    (∏ i, f (u i)) = ∏ i, f (v i) := by
  obtain ⟨σ, e⟩ := exists_perm_of_histogram_eq h
  simp_rw [e]
  exact (Equiv.prod_comp σ (fun i => f (u i))).symm

/-- The sequence of labels $i \mapsto x(u_i)$. -/
private def labelSeq (x : E → ℕ) (u : Fin n → E) := fun i => x (u i)

/-- The marginal of $P$ at $e$ for the label $x$: the sum of $P(f)$ over the $f$ with $x(f) = x(e)$.
-/
private def marginal (x : E → ℕ) (P : E → ℝ) (e : E) := ∑ f, if x e = x f then P f else 0

omit [DecidableEq E] in
/-- The sum of $\prod_i P(v_i)$ over the sequences $v$ with the labels of $u$ is the product over
$i$ of the marginals of $P$ at $u_i$. -/
private theorem sum_prod_eq_prod_marginal (x : E → ℕ) (P : E → ℝ) (u : Fin n → E) :
    (∑ v : Fin n → E, if labelSeq x u = labelSeq x v then ∏ i, P (v i) else 0) =
      ∏ i, marginal x P (u i) := by
  unfold marginal
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  split
  · next h => exact prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · next h =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

/-- If $P > 0$ and every $v \in C$ has $\prod_i P(v_i) = \prod_i P(u_i)$ and the labels of some
sequence with the histogram of $u$, then the labels on $C$ have fibres bounded by
$\prod_i m(u_i) / \prod_i P(u_i)$, where $m$ is the marginal of $P$ for the label $x$. -/
private theorem boundedFibers_labelSeq (x : E → ℕ) (P : E → ℝ) (hp : ∀ e, 0 < P e) (u : Fin n → E)
    (C : Finset (Fin n → E)) (mass : ∀ v ∈ C, (∏ i, P (v i)) = ∏ i, P (u i))
    (typ : ∀ v ∈ C, ∃ w, histogram u = histogram w ∧ labelSeq x v = labelSeq x w) :
    BoundedFibers C (labelSeq x) ((∏ i, marginal x P (u i)) / ∏ i, P (u i)) := by
  intro v hv
  obtain ⟨w, hw, ew⟩ := typ v hv
  rw [le_div_iff₀ (prod_pos fun i _ => hp _), prod_eq_of_histogram_eq hw (marginal x P),
    ← sum_prod_eq_prod_marginal]
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum_of_subset_of_nonneg (s := C.filter fun f => labelSeq x v =
    labelSeq x f) ?_ ?_).trans' ?_
  · exact subset_univ _
  · intro a _ _
    split
    · exact prod_nonneg fun i _ => (hp _).le
    · exact le_rfl
  · apply le_of_eq
    refine sum_congr (by congr 5) ?_
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ha
    rw [ite_eq_left (ew.symm.trans h₂), mass a h₁]

/-- For $P(e) = a(x(e))\,b(y(e))\,c(z(e)) > 0$ and a sequence $u$ of length $n$: a packing of the
product of the parts at $u_1, \dots, u_n$ into the product of $n$ copies of $A$, indexed by the
sequences with the histogram of $u$, with the fibre bound $\prod_i m(u_i) / \prod_i P(u_i)$ for each
label, where $m$ is the marginal of $P$ for that label. -/
private def BlockDecomposition.typePacking (r : BlockDecomposition A E) (u : Fin n → E)
    (a b c : ℕ → ℝ)
    (P : E → ℝ) (hp : ∀ e, 0 < P e) (pp : ∀ e, P e = a (r.x e) * b (r.y e) * c (r.z e)) :
    CopyPacking (piTensor (fun _ : Fin n => A)) (piTensor fun i => r.part (u i)) (Fin n → E) (Fin n)
      ((∏ i, marginal r.x P (u i)) / ∏ i, P (u i))
      ((∏ i, marginal r.y P (u i)) / ∏ i, P (u i))
      ((∏ i, marginal r.z P (u i)) / ∏ i, P (u i)) := by
  classical
  let s := univ.filter (fun v => histogram u = histogram v)
  let ok (x : E → ℕ) (v : Fin n → E) := ∃ w, histogram u = histogram w ∧ labelSeq x v = labelSeq x w
  let C := univ.filter (fun v => ok r.x v ∧ ok r.y v ∧ ok r.z v)
  have same (v) (x : E → ℕ) (f : ℕ → ℝ) (h : ok x v) :
      (∏ i, f (x (v i))) = ∏ i, f (x (u i)) := by
    obtain ⟨w, hw, ew⟩ := h
    exact (prod_congr rfl (fun i _ => congrArg f (congrFun ew i))).trans
      (prod_eq_of_histogram_eq hw (fun e => f (x e))).symm
  have mass (v) (hv : v ∈ C) : (∏ i, P (v i)) = ∏ i, P (u i) := by
    obtain ⟨hx, hy, hz⟩ := (mem_filter.mp hv).2
    simp_rw [pp, prod_mul_distrib, same v r.x a hx, same v r.y b hy, same v r.z c hz]
  have perm (v) (hv : v ∈ s) := exists_perm_of_histogram_eq (mem_filter.mp hv).2
  choose σ hσ using perm
  let copy (v) (hv : v ∈ s) : CoordinateMap (piTensor fun i => r.part (u i))
    (piTensor (fun _ : Fin n => A)) := {
    x := fun x i => (r.emb (u (σ v hv i))).x (x (σ v hv i))
    y := fun y i => (r.emb (u (σ v hv i))).y (y (σ v hv i))
    z := fun z i => (r.emb (u (σ v hv i))).z (z (σ v hv i))
    eq := fun x y z => (Equiv.prod_comp (σ v hv) (fun j => (r.part (u j)).t (x j) (y j)
      (z j))).symm.trans
      (prod_congr rfl fun i _ => (r.emb _).eq _ _ _) }
  refine {
    s := s, c := C, sub := ?_, x := labelSeq r.x, y := labelSeq r.y, z := labelSeq r.z,
    inj := fun e f h j => funext fun i => r.inj _ _ (congrFun h i) (congrFun j i),
    tight := fun e f => funext fun i => r.tight (e i) (f i), small := fun e j => r.small (e j),
    fibreX := boundedFibers_labelSeq _ P hp u C mass fun v hv => (mem_filter.mp hv).2.1,
    fibreY := boundedFibers_labelSeq _ P hp u C mass fun v hv => (mem_filter.mp hv).2.2.1,
    fibreZ := boundedFibers_labelSeq _ P hp u C mass fun v hv => (mem_filter.mp hv).2.2.2,
    copy := copy, cross := ?_ }
  · intro v hv
    have hv' := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, ⟨v, hv', rfl⟩, ⟨v, hv', rfl⟩, ⟨v, hv', rfl⟩⟩
  · intro e he f hf g hg x y z ne
    have one (i : Fin n) := r.cross (u (σ e he i)) (u (σ f hf i)) (u (σ g hg i))
      (x (σ e he i)) (y (σ f hf i)) (z (σ g hg i))
      (fun h => ne (prod_eq_zero (mem_univ i) h))
    choose v h using one
    have ex : labelSeq r.x e = labelSeq r.x v := funext fun i =>
      (congrArg r.x (hσ e he i)).trans (h i).1
    have fy : labelSeq r.y f = labelSeq r.y v := funext fun i =>
      (congrArg r.y (hσ f hf i)).trans (h i).2.1
    have gz : labelSeq r.z g = labelSeq r.z v := funext fun i =>
      (congrArg r.z (hσ g hg i)).trans (h i).2.2
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, ⟨e, (mem_filter.mp he).2, ex.symm⟩,
      ⟨f, (mem_filter.mp hf).2, fy.symm⟩, ⟨g, (mem_filter.mp hg).2, gz.symm⟩⟩, ex, fy, gz⟩

omit [DecidableEq E] in
/-- The marginals of a positive function are positive. -/
private theorem marginal_pos {P : E → ℝ} (hp : ∀ e, 0 < P e) (x : E → ℕ) (e : E) :
    0 < marginal x P e := by
  apply sum_pos' _ ⟨e, mem_univ _, by simp [hp]⟩
  intro f _; split <;> simp [le_of_lt (hp _)]

/-! ### Bounds from block decompositions -/

/-- The exponential of a third of the cyclic value of $A$. -/
private abbrev cubeRootValue (p : TensorValuation F) (A : NonzeroTensor F) : ℝ := exp
    (cyclicValue p A / 3)

/-- Let $P(e) = a(x(e))\,b(y(e))\,c(z(e)) > 0$ and $s > 0$ with
$s(e)^3\, m_x(e)\, m_y(e)\, m_z(e) \le \exp(c_e)\, P(e)^3$ for every $e$, where $m_x, m_y, m_z$ are
the marginals of $P$ for the three labels and $c_e$ is the cyclic value of the part $e$. Then the
number of sequences with the histogram of $u$, times $\prod_i s(u_i)$, is at most the $n$-th power
of `cubeRootValue p A`; the cyclic values are those of the valuation $p$. -/
private theorem card_mul_prod_le (p : TensorValuation F) (r : BlockDecomposition A E)
    (a b c : ℕ → ℝ)
    (P : E → ℝ) (hp : ∀ e, 0 < P e) (pp : ∀ e, P e = a (r.x e) * b (r.y e) * c (r.z e))
    (s : E → ℝ) (hs : ∀ e, 0 < s e)
    (score : ∀ e, (s e) ^ 3 * (marginal r.x P e * marginal r.y P e * marginal r.z P e) ≤
      exp (cyclicValue p (r.part e)) * (P e) ^ 3) (u : Fin n → E) :
    (#{v | histogram u = histogram v} : ℝ) * (∏ i, s (u i)) ≤ cubeRootValue p A ^ n := by
  let t := r.typePacking u a b c P hp pp
  have hpos : 0 < t.s.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have h := t.cyclicValue_add_le p hpos
  have ha : cyclicValue p (piTensor (fun _ : Fin n => A)) = n * cyclicValue p A := by
    simp [cyclicValue_piTensor]
  have l (i : Fin n) : 3 * log (s (u i)) + (log (marginal r.x P (u i)) +
      log (marginal r.y P (u i)) + log (marginal r.z P (u i))) ≤ cyclicValue p (r.part (u i)) + 3 *
        log (P (u i)) := by
    have m₁ := marginal_pos hp r.x (u i)
    have m₂ := marginal_pos hp r.y (u i)
    have m₃ := marginal_pos hp r.z (u i)
    have h₁ := hs (u i)
    have h₂ := hp (u i)
    have l := log_le_log (by positivity) (score (u i))
    rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
        log_pow] at l
    norm_num at l; exact l
  have acc := sum_le_sum (s := univ) (fun i _ => l i)
  simp only [sum_add_distrib, ← mul_sum] at acc
  have mx (x : E → ℕ) : 0 < ∏ i, marginal x P (u i) := prod_pos fun _ _ => marginal_pos hp _ _
  have m₁ := mx r.x
  have m₂ := mx r.y
  have m₃ := mx r.z
  have m₄ : 0 < ∏ i, P (u i) := prod_pos fun _ _ => hp _
  rw [cyclicValue_piTensor, ha, log_mul (by positivity) (by positivity), log_mul (by positivity)
    (by positivity),
      log_div m₁.ne' m₄.ne', log_div m₂.ne' m₄.ne', log_div m₃.ne' m₄.ne',
      log_prod (fun _ _ => (hp _).ne'), log_prod (fun _ _ => (marginal_pos hp r.x _).ne'),
      log_prod (fun _ _ => (marginal_pos hp r.y _).ne'), log_prod
        (fun _ _ => (marginal_pos hp r.z _).ne')] at h
  change (t.s.card : ℝ) * _ ≤ exp _ ^ n
  have ms : 0 < ∏ i, s (u i) := prod_pos fun _ _ => hs _
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) ms.ne', log_prod (fun _ _ => (hs _).ne'), log_pow, log_exp]
  linarith only [h, acc]

omit [DecidableEq E] in
/-- Let $P(e) = a(x(e))\,b(y(e))\,c(z(e)) > 0$ and $s > 0$ with
$s(e)^3\, m_x(e)\, m_y(e)\, m_z(e) \le \exp(c_e)\, P(e)^3$ for every $e$, where $m_x, m_y, m_z$ are
the marginals of $P$ for the three labels and $c_e$ is the cyclic value of the part $e$. Then
$\sum_e s(e)$ is at most `cubeRootValue p A`; the cyclic values are those of the valuation $p$. -/
private theorem sum_le_cubeRootValue (p : TensorValuation F) (r : BlockDecomposition A E)
    (a b c : ℕ → ℝ)
    (P : E → ℝ) (hp : ∀ e, 0 < P e) (pp : ∀ e, P e = a (r.x e) * b (r.y e) * c (r.z e))
    (s : E → ℝ) (hs : ∀ e, 0 < s e)
    (score : ∀ e, (s e) ^ 3 * (marginal r.x P e * marginal r.y P e * marginal r.z P e) ≤
      exp (cyclicValue p (r.part e)) * (P e) ^ 3) : (∑ i, s i) ≤ cubeRootValue p A := by
  classical
  have h (n : ℕ) : (∑ i, s i) ^ n ≤ ((n : ℝ) + 1) ^ Fintype.card E * cubeRootValue p A ^ n := by
    have hb (z : E → Fin (n + 1)) : (∑ u : Fin n → E with histogram u = z, ∏ i, s (u i)) ≤
      cubeRootValue p A ^ n := by
      by_cases h : ∃ u : Fin n → E, histogram u = z
      · obtain ⟨u, rfl⟩ := h
        refine le_trans (b := (#{v | histogram u = histogram v} : ℝ) * ∏ i, s (u i)) ?_
          (card_mul_prod_le p r a b c P hp pp s hs score u)
        rw [← nsmul_eq_mul, ← sum_const]
        apply le_of_eq; refine sum_congr (by ext; simp [eq_comm]) ?_
        intro v hv
        exact (prod_eq_of_histogram_eq (mem_filter.mp hv).2 s).symm
      · have he : (univ.filter (fun u : Fin n → E => histogram u = z)) = ∅ := by
          ext v
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact fun e => h ⟨v, e⟩
        rw [he, sum_empty]; exact pow_nonneg (exp_pos _).le _
    rw [Fintype.sum_pow, ← sum_fiberwise _ histogram]
    apply (sum_le_sum fun z _ => hb z).trans
    simp
  by_contra! bad
  have m := exp_pos (cyclicValue p A / 3)
  change 0 < cubeRootValue p A at m
  have sp := m.trans bad
  let d := log (∑ i, s i) - log (cubeRootValue p A)
  have dp : 0 < d := sub_pos.mpr (log_lt_log m bad)
  let δ := d / (4 * ((Fintype.card E : ℝ) + 1))
  have dpos : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ n + 1 by linarith) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn1⟩ := ((ht.eventually (isLittleO_log_id_atTop.bound dpos)).and
    (eventually_ge_atTop 1)).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)] at hn
  have hx := (le_abs_self _).trans hn
  have hy := log_le_log (pow_pos sp n) (h n)
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at hy
  have he : 4 * ((Fintype.card E : ℝ) + 1) * δ = d := by unfold δ; field_simp
  have hz : (Fintype.card E : ℝ) * log (n + 1 : ℝ) < (n : ℝ) * d := by
    calc
      _ ≤ (Fintype.card E : ℝ) * (δ * (n + 1)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ (Fintype.card E : ℝ) * (δ * (2 * n)) := by gcongr; linarith
      _ < (n : ℝ) * d := by rw [← he]; nlinarith [show 0 < (n : ℝ) * δ by positivity,
        show 0 ≤ (Fintype.card E : ℝ) * n * δ by positivity]
  unfold d at hz
  linarith only [hz, hy]

end Types

/-! ### Ratings -/

section Layers

/-- The scale $10^9$ of ratings. -/
abbrev ratingScale : ℕ := 1000000000

/-- `Rating A v`: $v \le 10^9 \exp(c(A))$ for every valuation with `MatMulBound`, where $c(A)$ is
the cyclic value of $A$. -/
def Rating (A : NonzeroTensor F) (v : ℕ) :=
  ∀ p : TensorValuation F, p.MatMulBound → (v : ℝ) ≤ ratingScale * exp (cyclicValue p A)

/-- A rating of $A$ is a rating of its cyclic shift. -/
private theorem Rating.shift {v : ℕ} (h : Rating A v) : Rating (cyclicShift A) v := by
  intro p hp
  have eq : cyclicValue p (cyclicShift A) = cyclicValue p A := by
    change p.v (cyclicShift A) + p.v (cyclicShift (cyclicShift A)) + p.v A = _
    unfold cyclicValue; ring
  rw [eq]; exact h p hp

/-- For every valuation, the cyclic value of $AB$ is the sum of those of $A$ and $B$. -/
theorem cyclicValue_mul (p : TensorValuation F) (A B : NonzeroTensor F) : cyclicValue p (A * B) =
    cyclicValue p A + cyclicValue p B := by
  change p.v (A * B) + p.v (cyclicShift A * cyclicShift B) + p.v (cyclicShift (cyclicShift A) *
    cyclicShift (cyclicShift B)) = _
  rw [p.mul, p.mul, p.mul]; unfold cyclicValue; ring

/-- For a valuation $p$ with `MatMulBound`: if $A_{i\,y_j\,z_k}$ is $1$ for $j = k$ and $0$
otherwise, for a coordinate $i$ and all $j, k < n$, where $n > 0$, then $2.373689703 \log n$ is at
most the cyclic value of $A$ for $p$. -/
private theorem mul_log_le_cyclicValue (p : TensorValuation F) (hp : p.MatMulBound) (n : ℕ)
    (hn : 0 < n) (i : A.X)
    (y : Fin n → A.Y)
    (z : Fin n → A.Z) (h : ∀ j k, A.t i (y j) (z k) = if j = k then 1 else 0) :
    exponentBound * log n ≤ cyclicValue p A := by
  let B := A * cyclicShift A * cyclicShift (cyclicShift A)
  have le : RankLE (matMulTensor F n hn) B := by
    refine rankLE_of_map (A := matMulTensor F n hn) (B := B) (fun a => ((i, y a.2), z a.1))
      (fun b => ((y b.2, z b.1), i)) (fun c => ((z c.1, i), y c.2)) ?_
    intro a b c
    change (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1 : F) else 0) =
      A.t i (y b.2) (z c.1) * A.t i (y a.2) (z b.1) * A.t i (y c.2) (z a.1)
    simp only [h, ite_zero_mul_ite_zero, one_mul]
    grind
  have k := (hp n hn).trans (p.mono le)
  unfold B at k
  rw [p.mul, p.mul] at k
  exact k

/-! ### Graded tensors and their blocks -/

/-- A tensor $t$ on one finite type $I$ with weights $\mathrm{wt} : I \to \mathbb{N}$, such that
$t_{ijk} = t_{kij}$; every nonzero $t_{ijk}$ has weights of sum $d$; for all $a + b + c = d$ some
$t_{ijk} = 1$ has weights $a, b, c$; and a coordinate `unit` of weight $0$ and a map `rev` with
$\mathrm{wt}(i) + \mathrm{wt}(\mathrm{rev}(i)) = d$ have $t_{\mathrm{unit}\, i\, \mathrm{rev}(j)}$
equal to $1$ for $i = j$ and to $0$ otherwise. -/
structure GradedTensor (F : Type u) [Field F] (d : ℕ) where
  /-- The coordinate type. -/
  I : Type
  [fi : Fintype I]
  [eq : DecidableEq I]
  /-- The coefficients. -/
  t : I → I → I → F
  /-- The weights. -/
  wt : I → ℕ
  /-- The unit coordinate. -/
  unit : I
  /-- The reverse of each coordinate. -/
  rev : I → I
  w0 : wt unit = 0
  flip : ∀ i, wt i + wt (rev i) = d
  pair : ∀ i j, t unit i (rev j) = if i = j then 1 else 0
  sym : ∀ i j k, t i j k = t k i j
  tight : ∀ i j k, t i j k ≠ 0 → wt i + wt j + wt k = d
  live : ∀ a b c : ℕ, a + b + c = d → ∃ i j k, wt i = a ∧ wt j = b ∧ wt k = c ∧ t i j k = 1

attribute [instance] GradedTensor.fi GradedTensor.eq
variable {d : ℕ}

/-- The weights $0$, $1$ and $2$ of the coordinates $0$, $1, \dots, 5$ and $6$ of `Fin 7`. -/
def cwWeight (i : Fin 7) : ℕ := if i = 0 then 0 else if i = 6 then 2 else 1

/-- The map of `Fin 7` exchanging $0$ and $6$ and fixing $1, \dots, 5$. -/
def cwReverse (i : Fin 7) : Fin 7 := if i = 0 then 6 else if i = 6 then 0 else i

/-- `cwTensor F` with the weights `cwWeight`, as a graded tensor of total weight $2$. -/
abbrev cwGraded (F : Type u) [Field F] : GradedTensor F 2 where
  I := Fin 7
  t := (cwTensor F).t
  wt := cwWeight
  unit := 0
  rev := cwReverse
  w0 := rfl
  flip := by decide
  pair i j := by
    simp only [cwReverse]
    grind (splits := 16)
  sym i j k := by simp only; grind (splits := 16)
  tight i j k := by simp only [cwWeight]; grind (splits := 20)
  live a b c h := by
    let u (a : ℕ) : Fin 7 := if a = 0 then 0 else if a = 2 then 6 else 1
    refine ⟨u a, u b, u c, ?_, ?_, ?_, ?_⟩ <;> simp only [u, cwWeight] <;> grind (splits := 16)

/-- The square of a graded tensor: its coordinates are the pairs, its coefficients the products, its
weights the sums, and its total weight is $2d$. -/
abbrev GradedTensor.sq (r : GradedTensor F d) : GradedTensor F (d + d) where
  I := r.I × r.I
  t i j k := r.t i.1 j.1 k.1 * r.t i.2 j.2 k.2
  wt i := r.wt i.1 + r.wt i.2
  unit := (r.unit, r.unit)
  rev i := (r.rev i.1, r.rev i.2)
  w0 := by simp [r.w0]
  flip i := by have := r.flip i.1; have := r.flip i.2; dsimp; omega
  pair i j := by simp only [r.pair, ite_zero_mul_ite_zero, one_mul, Prod.ext_iff]
  sym i j k := congrArg₂ (· * ·) (r.sym _ _ _) (r.sym _ _ _)
  tight i j k h := by
    have h₁ := r.tight _ _ _ (left_ne_zero_of_mul h)
    have h₂ := r.tight _ _ _ (right_ne_zero_of_mul h)
    omega
  live a b c h := by
    let i := min a d
    let j := min b (d - i)
    let k := d - i - j
    have h₁ : i + j + k = d := by unfold k j i; omega
    have h₂ : a - i + (b - j) + (c - k) = d := by unfold k j i; omega
    obtain ⟨x, y, z, hx, hy, hz, t⟩ := r.live _ _ _ h₁
    obtain ⟨x', y', z', hx', hy', hz', t'⟩ := r.live _ _ _ h₂
    refine ⟨(x, x'), (y, y'), (z, z'), ?_, ?_, ?_, ?_⟩ <;> dsimp <;> simp only [hx, hy, hz, hx',
      hy', hz', t, t', one_mul] <;>
      (simp only [k, j, i] at *; omega)

/-- The underlying tensor of a graded tensor. -/
abbrev GradedTensor.whole (r : GradedTensor F d) : NonzeroTensor F where
  X := r.I
  Y := r.I
  Z := r.I
  t := r.t
  live := ⟨r.unit, r.unit, r.rev r.unit, by simp [r.pair]⟩

/-- The block of weights $(a, b, c)$: the coefficients at coordinates of weights $a$, $b$ and $c$.
-/
abbrev GradedTensor.slice (r : GradedTensor F d) (a b c : ℕ)
    (h : a + b + c = d) : NonzeroTensor F where
  X := {i // r.wt i = a}
  Y := {j // r.wt j = b}
  Z := {k // r.wt k = c}
  t x y z := r.t x y z
  live := by
    obtain ⟨x, y, z, hx, hy, hz, t⟩ := r.live a b c h
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, t⟩

variable {a b c v : ℕ}

/-- A rating of the block of weights $(a, b, c)$ is a rating of the block $(b, c, a)$. -/
theorem rating_slice_shift {r : GradedTensor F d} {h : a + b + c = d}
    (hv : Rating (r.slice a b c h) v) :
    Rating (r.slice b c a (by omega)) v := by
  have e : r.slice b c a (by omega) = cyclicShift (r.slice a b c h) := by
    have ht : (fun (x : {i // r.wt i = b}) (y : {i // r.wt i = c}) (z : {i // r.wt i = a}) =>
      r.t x y z) = fun (x : {i // r.wt i = b}) (y : {i // r.wt i = c}) (z : {i // r.wt i = a}) =>
        r.t z x y := funext fun _ => funext fun _ => funext fun _ => r.sym _ _ _
    simp only [GradedTensor.slice, cyclicShift, ht]
  rw [e]; exact hv.shift

/-- If $n$ coordinates have weight $b$ and $v^{190} \le 10^{1710} n^{451}$, then $v$ is a rating of
the block of weights $(0, b, c)$. -/
theorem rating_slice_zero (r : GradedTensor F d) {h : 0 + b + c = d} {n : ℕ}
    (card : Fintype.card {i // r.wt i = b} = n)
    (cert : v ^ 190 ≤ ratingScale ^ 190 * n ^ 451) : Rating (r.slice 0 b c h) v := by
  intro p hp
  have hn : 0 < n := by
    obtain ⟨-, y, -, -, hy, -, -⟩ := r.live 0 b c h
    exact card ▸ Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
  let y : Fin n ≃ {i // r.wt i = b} := (Fintype.equivFinOfCardEq card).symm
  let z (i : Fin n) : {i // r.wt i = c} := ⟨r.rev (y i), by
    have := r.flip (y i); have := (y i).property; omega⟩
  have lower := mul_log_le_cyclicValue (A := r.slice 0 b c h) p hp n hn ⟨r.unit, r.w0⟩ y z (by
    intro i j
    change r.t r.unit (y i) (r.rev (y j)) = _
    simp only [r.pair, Subtype.val_inj, y.apply_eq_iff_eq])
  let V := cyclicValue p (r.slice 0 b c h)
  have cmp : 451 * log n ≤ 190 * V := by
    unfold V; unfold exponentBound at lower; linarith [log_natCast_nonneg n]
  have sc : 0 < (ratingScale : ℝ) := by norm_num [ratingScale]
  apply le_of_pow_le_pow_left₀ (by decide : (190 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul]
  have le : (n : ℝ) ^ 451 ≤ exp (↑(190 : ℕ) * V) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_exp]
    norm_num; exact cmp
  exact le_trans (by exact_mod_cast cert : (v : ℝ) ^ 190 ≤ (ratingScale : ℝ) ^ 190 * (n : ℝ) ^ 451)
    (mul_le_mul_of_nonneg_left le (by positivity))

end Layers

/-! ### Tables -/

/-- A table of $n$ rows with labels $x_i$, $y_i$, $z_i$, scores $s_i$ and bounds $l_i$, and weight
functions $a$, $b$, $c$ on the labels. -/
structure LaserTable (n : ℕ) where
  /-- The first label of each row. -/
  x : Fin n → ℕ
  /-- The second label of each row. -/
  y : Fin n → ℕ
  /-- The third label of each row. -/
  z : Fin n → ℕ
  /-- The weight function of the first label. -/
  a : ℕ → ℕ
  /-- The weight function of the second label. -/
  b : ℕ → ℕ
  /-- The weight function of the third label. -/
  c : ℕ → ℕ
  /-- The score of each row. -/
  s : Fin n → ℕ
  /-- The bound of each row. -/
  l : Fin n → ℕ

namespace LaserTable
variable {n : ℕ} (t : LaserTable n)

/-- The weight $P_i = a(x_i)\,b(y_i)\,c(z_i)$ of row $i$. -/
def weight (i : Fin n) := t.a (t.x i) * t.b (t.y i) * t.c (t.z i)

/-- The sum of a function over the rows. -/
def total (f : Fin n → ℕ) : ℕ := (List.ofFn f).sum

/-- `total f` is $\sum_i f(i)$. -/
private theorem total_eq (f : Fin n → ℕ) : total f = ∑ i, f i := List.sum_ofFn

/-- The mass of row $i$ for the label $x$: the sum of the weights $P_j$ of the rows $j$ with
$x_j = x_i$. -/
def mass (x : Fin n → ℕ) (i : Fin n) : ℕ := total fun j => if x i = x j then t.weight j else 0

/-- Row $i$ has positive weight $P_i$ and positive score $s_i$, and $s_i^3$ times its masses for the
three labels is at most $10^9\, l_i\, P_i^3$. -/
def Score (i : Fin n) : Prop :=
  0 < t.weight i ∧ 0 < t.s i ∧
  t.s i ^ 3 * (t.mass t.x i * t.mass t.y i * t.mass t.z i) ≤ ratingScale * t.l i * t.weight i ^ 3

/-- `Score` is decidable. -/
instance instDecidableScore (i : Fin n) : Decidable (t.Score i) := by unfold Score; infer_instance

/-- $v \cdot 10^{18} \le (\sum_i s_i)^3$. -/
def Result (v : ℕ) : Prop := v * ratingScale ^ 2 ≤ (total t.s) ^ 3
/-- `Result` is decidable. -/
instance instDecidableResult (v : ℕ) : Decidable (t.Result v) := by unfold Result; infer_instance

/-- For a block decomposition of $A$ with the labels of the table: if every row passes `Score`,
`Result v` holds and $l_i \le 10^{18} \exp(c_i)$ for every row $i$ and every valuation with
`MatMulBound`, where $c_i$ is the cyclic value of the part $i$, then $v$ is a rating of $A$. -/
private theorem rating_of_score (r : BlockDecomposition A (Fin n)) (hx : r.x = t.x) (hy : r.y = t.y)
    (hz : r.z = t.z)
    (v : ℕ) (score : ∀ i, t.Score i) (result : t.Result v)
    (low : ∀ i (p : TensorValuation F), p.MatMulBound → (t.l i : ℝ) ≤ (ratingScale : ℝ) ^ 2 * exp
      (cyclicValue p (r.part i))) :
    Rating A v := by
  intro p hp
  have sc : 0 < (ratingScale : ℝ) := by norm_num [ratingScale]
  let q (i : Fin n) : ℝ := t.weight i
  have hq (i) : 0 < q i := by unfold q; exact_mod_cast (score i).1
  have md (x : Fin n → ℕ) (i) : marginal x q i = t.mass x i := by
    simp [marginal, mass, total_eq, q, apply_ite (Nat.cast : ℕ → ℝ)]
  have h := sum_le_cubeRootValue p r (fun i => t.a i) (fun i => t.b i) (fun i => t.c i) q hq
    (fun i => by simp [q, weight, hx, hy, hz]) (fun i => t.s i / (ratingScale : ℝ))
    (fun i => div_pos (by exact_mod_cast (score i).2.1) sc) (by
      intro i
      rw [hx, hy, hz, md, md, md, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        _ ≤ (ratingScale : ℝ) * (t.l i : ℝ) * (q i) ^ 3 := by unfold q; exact_mod_cast (score i).2.2
        _ ≤ ratingScale * ((ratingScale : ℝ) ^ 2 * exp (cyclicValue p (r.part i))) * (q i) ^ 3 := by
          have := hq i; gcongr; exact low i p hp
        _ = _ := by ring)
  rw [← sum_div, ← Nat.cast_sum, ← total_eq, div_le_iff₀ sc] at h
  have he : cubeRootValue p A ^ 3 = exp (cyclicValue p A) := by
    unfold cubeRootValue; rw [← exp_nat_mul]; congr 1; norm_num; ring
  have h' := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow, he] at h'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos sc)
  exact (le_trans (by exact_mod_cast (show v * ratingScale ^ 2 ≤ (total t.s) ^ 3 from result) :
    (v : ℝ) * ratingScale ^ 2 ≤ (total t.s : ℝ) ^ 3) h').trans (by apply le_of_eq; ring)

/-- `Covers d a b c`: every row has labels of sum $d$ with $x_i \le a$, $y_i \le b$ and $z_i \le c$;
$x_i$ and $y_i$ together determine the row; and labels $x_i, y_j, z_k$ of sum $d$ are those of one
row. -/
structure Covers (d a b c : ℕ) : Prop where
  valid : ∀ i, t.x i + t.y i + t.z i = d ∧ t.x i ≤ a ∧ t.y i ≤ b ∧ t.z i ≤ c
  inj : ∀ i j, t.x i = t.x j → t.y i = t.y j → i = j
  cover : ∀ i j k, t.x i + t.y j + t.z k = d → ∃ h,
    t.x i = t.x h ∧ t.y j = t.y h ∧ t.z k = t.z h

/-- `Covers d a b c` holds if its first two conditions do and every $(i, j)$ with $i + j \le d$,
$i \le a$, $j \le b$ and $d - i - j \le c$ is $(x_h, y_h)$ for some row $h$. -/
theorem covers_of_forall {d a b c : ℕ}
    (valid : ∀ i, t.x i + t.y i + t.z i = d ∧ t.x i ≤ a ∧ t.y i ≤ b ∧ t.z i ≤ c)
    (inj : ∀ i j, t.x i = t.x j → t.y i = t.y j → i = j)
    (all : ∀ i : Fin (d + 1), ∀ j : Fin (d + 1), i.val + j.val ≤ d → i.val ≤ a → j.val ≤ b →
      d - i.val - j.val ≤ c → ∃ h, i.val = t.x h ∧ j.val = t.y h) : t.Covers d a b c := by
  refine ⟨valid, inj, ?_⟩
  intro i j k h
  have hi := valid i
  have hj := valid j
  have hk := valid k
  obtain ⟨w, e, g⟩ := all ⟨t.x i, by omega⟩ ⟨t.y j, by omega⟩ (by dsimp; omega) hi.2.1 hj.2.2.1
    (by dsimp; omega)
  change t.x i = _ at e
  change t.y j = _ at g
  have := valid w
  exact ⟨w, e, g, by omega⟩

variable {d a b c : ℕ}

/-- For a table with `Covers d d d d` and $d \le 8$: the blocks of weights $(x_i, y_i, z_i)$ of a
graded tensor of total weight $d$, as a block decomposition of the whole tensor. -/
private def outerDecomposition (r : GradedTensor F d) (hd : d ≤ 8)
    (h : t.Covers d d d d) : BlockDecomposition r.whole (Fin n) where
  x := t.x
  y := t.y
  z := t.z
  inj := h.inj
  tight e f := (h.valid e).1.trans (h.valid f).1.symm
  small e := by have := h.valid e; omega
  part e := r.slice (t.x e) (t.y e) (t.z e) (h.valid e).1
  emb _ := ⟨Subtype.val, Subtype.val, Subtype.val, fun _ _ _ => rfl⟩
  cross e f g x y z ne := h.cover e f g (by
    have h1 := r.tight x.val y.val z.val ne
    rw [x.property, y.property, z.property] at h1; exact h1)

/-- If $a + b + c = 2d$ and `Covers d a b c`, then $(a - x_i) + (b - y_i) + (c - z_i) = d$. -/
theorem sub_add_sub_add_sub (hd : a + b + c = d + d) (h : t.Covers d a b c) (e : Fin n) :
    a - t.x e + (b - t.y e) + (c - t.z e) = d := by
  have := h.valid e; omega

/-- For a table with `Covers d a b c`, $a + b + c = 2d$ and $d \le 8$: the products of the blocks of
weights $(x_i, y_i, z_i)$ and $(a - x_i, b - y_i, c - z_i)$ of a graded tensor of total weight $d$,
as a block decomposition of the block $(a, b, c)$ of its square. -/
private def innerDecomposition (r : GradedTensor F d) (hd : d ≤ 8) (hs : a + b + c = d + d)
    (h : t.Covers d a b c) :
    BlockDecomposition (r.sq.slice a b c hs) (Fin n) where
  x := t.x
  y := t.y
  z := t.z
  inj := h.inj
  tight e f := (h.valid e).1.trans (h.valid f).1.symm
  small e := by have := h.valid e; omega
  part e := r.slice (t.x e) (t.y e) (t.z e) (h.valid e).1 *
    r.slice (a - t.x e) (b - t.y e) (c - t.z e) (t.sub_add_sub_add_sub hs h e)
  emb e := by
    have v := h.valid e
    refine ⟨fun x => ⟨(x.1.val, x.2.val), ?_⟩, fun y => ⟨(y.1.val, y.2.val), ?_⟩,
      fun z => ⟨(z.1.val, z.2.val), ?_⟩, fun _ _ _ => rfl⟩
    · exact (congrArg₂ (· + ·) x.1.property x.2.property).trans (Nat.add_sub_of_le v.2.1)
    · exact (congrArg₂ (· + ·) y.1.property y.2.property).trans (Nat.add_sub_of_le v.2.2.1)
    · exact (congrArg₂ (· + ·) z.1.property z.2.property).trans (Nat.add_sub_of_le v.2.2.2)
  cross e f g x y z ne := h.cover e f g (by
    have h1 := r.tight x.1.val y.1.val z.1.val (left_ne_zero_of_mul ne)
    rw [x.1.property, y.1.property, z.1.property] at h1; exact h1)

/-- For a table with `Covers d a b c`, $a + b + c = 2d$ and $d \le 8$, whose rows pass `Score`, with
`Result v`, and with $l_i = j_i k_i$ for a rating $j_i$ of the block of weights $(x_i, y_i, z_i)$
and a rating $k_i$ of the block $(a - x_i, b - y_i, c - z_i)$ of a graded tensor of total weight
$d$: $v$ is a rating of the block $(a, b, c)$ of its square. -/
theorem rating_sq_slice (r : GradedTensor F d) (hd : d ≤ 8) (hs : a + b + c = d + d)
    (h : t.Covers d a b c)
    (v : ℕ) (score : ∀ i, t.Score i) (result : t.Result v)
    (low : ∀ i, ∃ j k, t.l i = j * k ∧ Rating (r.slice (t.x i) (t.y i) (t.z i) (h.valid i).1) j ∧
      Rating (r.slice (a - t.x i) (b - t.y i) (c - t.z i) (t.sub_add_sub_add_sub hs h i)) k) :
    Rating (r.sq.slice a b c hs) v := by
  apply t.rating_of_score (t.innerDecomposition r hd hs h) rfl rfl rfl v score result
  intro i p hp
  obtain ⟨j, k, hk, h1, h2⟩ := low i
  rw [hk, Nat.cast_mul]
  refine (mul_le_mul (h1 p hp) (h2 p hp) (by positivity) (by positivity)).trans_eq ?_
  change _ = _ * exp (cyclicValue p (_ * _))
  rw [cyclicValue_mul, exp_add]; ring

/-- For a table with `Covers d d d d` and $d \le 8$, whose rows pass `Score`, with `Result v`, and
with $l_i = 10^9 j_i$ for a rating $j_i$ of the block of weights $(x_i, y_i, z_i)$ of a graded
tensor of total weight $d$: $v$ is a rating of the whole tensor. -/
theorem rating_whole (r : GradedTensor F d) (hd : d ≤ 8) (h : t.Covers d d d d)
    (v : ℕ) (score : ∀ i, t.Score i) (result : t.Result v)
    (low : ∀ i, ∃ j, t.l i = j * ratingScale ∧ Rating (r.slice (t.x i) (t.y i) (t.z i)
      (h.valid i).1) j) :
    Rating r.whole v := by
  apply t.rating_of_score (t.outerDecomposition r hd h) rfl rfl rfl v score result
  intro i p hp
  obtain ⟨j, hj, h1⟩ := low i
  rw [hj, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (h1 p hp) (by positivity : (0 : ℝ) ≤ ratingScale)).trans_eq (by
    simp only [outerDecomposition]; ring)

end LaserTable

end

end Cslib.Complexity.Algebraic.LaserMethod
