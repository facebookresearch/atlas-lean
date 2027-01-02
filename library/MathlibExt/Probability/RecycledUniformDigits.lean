/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recycling unused ranks to sample a uniform integer

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41. The exercise asks whether allowing uniform range queries changes two
randomized complexity classes. The arbitrary-base exact sampler, its finite tail optimality and
duration calculation are separate statements, not the class-level equivalence.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Probability.RecycledUniformDigits

open Finset Filter Topology

/-- **Prefix extension.** Append one base-$b$ digit to a depth-$t$ prefix encoded in base $b$.
This bijects pairs of an old prefix and a new digit with the prefixes one level deeper.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, concerns fair-bit simulation. This rank encoding also permits iid uniform
digits from any fixed finite base of size at least two. -/
def append (b t : ℕ) : Fin (b^t) × Fin b ≃ Fin (b^(t+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ b t).symm)

/-- **Finite bookkeeping state.** A published target value carries a prefix multiplicity index;
an unpublished prefix instead carries its residual value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. These two finite parts are used to
count prefixes, not as complexity parameters. -/
abbrev State (m q r : ℕ) := (Fin m × Fin q) ⊕ Fin r

/-- **Split a finite range.** For $m>0$, number complete blocks of size $m$ and separate the
final incomplete block. The quotient enumerates blocks and the remainder enumerates residual
ranks. At $m=0$ all ranks remain pending by convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. This quotient/remainder bijection
implements the recycling decision. -/
def cut (R m : ℕ) : Fin R ≃ State m (R/m) (R%m) :=
  ((((Equiv.prodComm _ _).trans finProdFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by rw [Nat.mul_comm]; exact Nat.div_add_mod R m)))).symm

/-- **One digit update.** Append a digit to a published multiplicity index or to a residual
value. Split the latter enlarged range and join newly completed blocks to the old ones.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. This update recycles every
incomplete block rather than discarding it. -/
def pack {m q r b : ℕ} : State m q r × Fin b ≃ State m (q*b + r*b/m) (r*b%m) :=
  (Equiv.sumProdDistrib _ _ _).trans <|
    (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)).sumCongr
      (finProdFinEquiv.trans (cut _ m))).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
    (((Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl _).prodCongr finSumFinEquiv)).sumCongr
      (Equiv.refl _))

/-- **Multiplicities by depth.** Track accepted prefixes per output and the residual range
size. At each step both old counts expand by the digit base before new complete blocks publish.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. This is the exact accounting
recurrence for the present sampler. -/
def shape (b m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1/m,1%m)
  | t+1 => let (q,r) := shape b m t; (q*b + r*b/m,r*b%m)

/-- **Bijection from digit words to sampler states.** Start by testing the one empty word,
then run the range update for each successive digit. The bijection carries a unique prefix for
each remaining value and each published (label, multiplicity index) pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. The recursive state bijection here
proves exact finite-depth counting. -/
def layout (b m : ℕ) : (t : ℕ) → Fin (b^t) ≃ State m (shape b m t).1 (shape b m t).2
  | 0 => cut 1 m
  | t+1 => (append b t).symm.trans (((layout b m t).prodCongr (Equiv.refl _)).trans pack)

private lemma size (b m t : ℕ) (hm : 0 < m) : shape b m t = (b^t/m,b^t%m) := by
  have H (s : ℕ) : (shape b m s).1*m + (shape b m s).2 = b^s ∧ (shape b m s).2 < m := by
    induction s with
    | zero => exact ⟨Nat.div_add_mod' 1 m, Nat.mod_lt _ hm⟩
    | succ s ih =>
      obtain ⟨hq,hr⟩ := ih; simp only [shape]; constructor
      · rw [add_mul, mul_assoc, mul_comm b m, ← mul_assoc, add_assoc, Nat.div_add_mod',
          ← add_mul,hq,pow_succ]
      · exact Nat.mod_lt _ hm
  obtain ⟨hs,hr⟩ := H t; rw [← hs]; ext <;>
    simp [Nat.add_comm _ (shape b m t).2, Nat.add_mul_div_right, hm, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]

/-- **Visible answer.** Forget the multiplicity index of a published label and expose pending
residual states only as unresolved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, asks about integer-draw simulation. Here finite-time output is
optional; for iid uniform digits with $b≥2$ and $m>0$, the limiting mass of each label is
$1/m$. -/
def view {m q r : ℕ} : State m q r → Option (Fin m) :=
  Sum.elim (some ∘ Prod.fst) (fun _ ↦ none)

/-- **Prefix decoder.** A published answer stays published; an unresolved prefix has one of
the residual ranks. On a fresh digit the residual value is multiplied by the base and the
digit is added. For $m>0$, complete target-sized blocks publish their position within the
block; only the last incomplete block continues. At $m=0$ all ranks remain pending by convention.
At every depth `layout` is bijective; `readDigit` forgets the multiplicity index of a published
label and the rank of an unresolved prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about simulating a uniform integer. The particular rank-recycling rule
and its arbitrary digit base are implemented here. -/
def readDigit (b m t : ℕ) (x : Fin (b ^ t)) : Option (Fin m) := view (layout b m t x)

/-- **Absorption.** For any prefix, label and next digit in the finite alphabets, if the label
has already been reported then the child prefix reports the same label. Thus probabilities of
published labels count disjoint first-hit cylinders, not independent restarts at every depth.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, contains no stopping-tree construction. This is the prefix consistency of the
present single-integer sampler. -/
theorem persists (b m t : ℕ) (x : Fin (b ^ t)) (d : Fin b) (y : Fin m)
    (h : readDigit b m t x = some y) :
    readDigit b m (t+1) (append b t (x,d)) = some y := by
  unfold readDigit at *; simp only [layout, Equiv.trans_apply, Equiv.symm_apply_apply] at ⊢
  change view (pack (layout b m t x,d)) = some y
  cases H : layout b m t x with
  | inl a => rw [H] at h; exact h
  | inr u => simp [H, view] at h

/-- **Exact prefix counts, including the conditional residual law.** For a positive target
size, each label has exactly the integer quotient of $b^t$ by $m$ accepted prefixes, while the
unresolved count is the remainder. By `residual`, each residual rank occurs for exactly one
prefix. Under i.i.d. uniform base-$b$ digits, conditional on still being unresolved after $t$
digits (when the remainder is positive), the residual index is uniform, not reset to a fresh trial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks for simulation robustness. These exact per-depth multiplicities of a
recycling sampler are derived here. -/
theorem counts (b m t : ℕ) (hm : 0 < m) :
    (∀ y : Fin m, #{x | readDigit b m t x = some y} = b^t/m) ∧
      #{x | readDigit b m t x = none} = b^t%m := by
  have move (P : Option (Fin m) → Prop) [DecidablePred P] :
      #{x | P (readDigit b m t x)} = #{s | P (@view m (shape b m t).1 (shape b m t).2 s)} := by
    rw [card_eq_sum_ones, sum_filter, card_eq_sum_ones, sum_filter]
    exact (layout b m t).sum_comp (fun s ↦ if P (view s) then (1 : ℕ) else 0)
  constructor
  · intro y; rw [move (· = some y),card_eq_sum_ones,sum_filter,Fintype.sum_sum_type,
      Fintype.sum_prod_type]; simp [view,size b m t hm]
  · rw [move (· = none),card_eq_sum_ones,sum_filter,Fintype.sum_sum_type]; simp [view,size b m t hm]

/-- **Residual range and block arithmetic.** At each depth the unresolved indices are in
bijection with the unresolved prefixes. The inverse of the splitter places a published pair
$(y,k)$ at $y+mk$, and a remaining index $u$ at $m\lfloor R/m\rfloor+u$. In particular these
are ordinary blocks of consecutive integers. An appended digit $d$ on residual index $u$ enters
the splitter at $d+bu$, not at a fresh uniform draw from the entire digit block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about integer generation. The residual bijection and positional
arithmetic are verified here for a single recycled draw. -/
theorem residual (b m t R : ℕ) (hm : 0 < m) :
    (shape b m t).2 = b^t%m ∧
    (∀ u : Fin (shape b m t).2, ∃! x, layout b m t x = Sum.inr u) ∧
    (∀ y : Fin m, ∀ k : Fin (R/m), ((cut R m).symm (.inl (y,k))).val = y.val + m*k.val) ∧
    (∀ u : Fin (R%m), ((cut R m).symm (.inr u)).val = R/m*m + u.val) ∧
    ∀ u : Fin (shape b m t).2, ∀ d : Fin b, (finProdFinEquiv (u,d)).val = d.val+b*u.val := by
  refine ⟨congrArg Prod.snd (size b m t hm), fun u ↦ ?_, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ⟨(layout b m t).symm (.inr u), Equiv.apply_symm_apply ..,
    fun x hx ↦ (layout b m t).injective (hx.trans (Equiv.apply_symm_apply ..).symm)⟩

/-- **Uniform cylinder mass.** For a finite map on base-$b$ prefixes, divide the number
classified as a given optional answer by $b^t$. For positive base this is the product-law
probability of that finite-depth event. For a persistent decoder, the pending answer measures
the stopping-time tail.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, uses random bits. These cylinder masses generalize the fair-bit experiment to
iid uniform base-$b$ digits for the finite stopping comparison. -/
noncomputable def mass {b m t : ℕ} (f : Fin (b ^ t) → Option (Fin m)) (y : Option (Fin m)) : ℝ :=
  (#{x | f x = y} : ℝ) / (b : ℝ)^t

private lemma total {N m : ℕ} (f : Fin N → Option (Fin m)) :
    #{x | f x = none} + ∑ y, #{x | f x = some y} = N := by
  rw [← Fintype.sum_option (fun z ↦ #{x | f x = z})]; simp [sum_card_fiberwise_eq_card_filter]

/-- **Pointwise tail optimality without finite-time fairness of competitors.** For a base
of at least two, positive target size, and any finite-depth classification whose mass already
published at each label does not exceed $1/m$, the recycled rule leaves no more mass unresolved.
This bound applies at each depth of any prefix-consistent tree extendible to a uniform output:
its published mass cannot later be withdrawn. No equality among its partial masses is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about robustness, not an exact optimality theorem. The per-label integer
capacity argument and the pointwise tail bound are proved here. -/
theorem optimal {b m t : ℕ} (hb : 1 < b) (hm : 0 < m) (f : Fin (b ^ t) → Option (Fin m))
    (cap : ∀ y, mass f (some y) ≤ (m : ℝ)⁻¹) : mass (readDigit b m t) none ≤ mass f none := by
  have hB : 0 < (b : ℝ)^t := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc (y : Fin m) : #{x | f x = some y} ≤ b^t/m := by
    have H := cap y; rw [mass, ← one_div, div_le_div_iff₀ hB hM, one_mul] at H
    exact (Nat.le_div_iff_mul_le hm).mpr (by exact_mod_cast H)
  have hs := sum_le_sum (s := univ) (fun y _ ↦ hc y)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
  have h := total f; have e := Nat.div_add_mod (b^t) m
  apply div_le_div_of_nonneg_right _ hB.le; exact_mod_cast (counts b m t hm).2.trans_le (by omega)

/-- **Exact tail and limits of the finite-prefix masses.** For a base $b\ge2$ and a positive
target size $m$, the fraction of the $b^t$ depth-$t$ prefixes that the decoder leaves unresolved
is exactly $(b^t\bmod m)/b^t$, and it tends to zero as $t\to\infty$. For each label, the
fraction of depth-$t$ prefixes that publish it tends to $1/m$. These are limits of masses of
finite prefixes; no infinite digit stream or stopping time is defined here. In particular, when
$m=1$ the unresolved fraction is zero at every depth.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, does not assert optimal exact sampling or a tail formula. The tail formula and
the limits are derived here for this specific finite-target digit procedure. -/
theorem eventual (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    let tail := fun t ↦ mass (readDigit b m t) none
    (∀ t, tail t = (↑(b^t%m) : ℝ)/(b : ℝ)^t) ∧ Tendsto tail atTop (𝓝 0) ∧
      ∀ y : Fin m, Tendsto (fun t ↦ mass (readDigit b m t) (some y)) atTop (𝓝 (m : ℝ)⁻¹) := by
  intro tail
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have tailEq t : tail t = (↑(b^t%m) : ℝ)/(b : ℝ)^t := by simp [tail,mass,(counts b m t hm).2]
  have hlim : Tendsto tail atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ by rw [tailEq]; positivity) (g := fun t ↦ m * ((b : ℝ)⁻¹)^t) ?_ ?_
    · intro t; rw [tailEq, inv_pow, ← div_eq_mul_inv]; gcongr; exact_mod_cast (Nat.mod_lt _ hm).le
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le)
        (inv_lt_one_of_one_lt₀ hb')).const_mul (m : ℝ)
  refine ⟨tailEq,hlim,?_⟩; intro y
  have H t : mass (readDigit b m t) (some y) = (1-tail t)/m := by
    rw [mass,(counts b m t hm).1 y,tailEq]
    have he : (m : ℝ) * ↑(b^t/m) + ↑(b^t%m) = (b : ℝ)^t := by exact_mod_cast Nat.div_add_mod (b^t) m
    field_simp; linarith
  simp_rw [H]; simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim).div_const (m : ℝ)

/-- **Tail sums of the unresolved fraction, with a base-dependent overhead.** For a base
$b\ge2$, a positive target size $m$ and any natural $k$ with $m\le b^k$, the unresolved
fractions at all depths $t$ form a summable series whose sum is at most $k+b/(b-1)$. Now take
any competitor: for each depth $t$, a map sending each depth-$t$ prefix to a label or to
"unresolved", such that at every depth each label is published on at most a fraction $1/m$ of
the prefixes. Then for every $K$, the sum of the recycled sampler's unresolved fractions over
the depths $t<K$ is at most the same sum for the competitor; and if the competitor's unresolved
fractions are summable, the whole series for the recycled sampler is at most the competitor's.
These are sums of finite-prefix tail masses; their identification with an expected number of
digits is not formalized here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, asks about computational robustness. The tail-sum bound and comparison here
concern only one exact uniform draw and are derived here. -/
theorem mean (b m k : ℕ) (hb : 1 < b) (hm : 0 < m) (hk : m ≤ b ^ k) :
    let tail := fun t ↦ mass (readDigit b m t) none
    Summable tail ∧ (∑' t, tail t) ≤ k + (b : ℝ)/(b-1) ∧
      ∀ f : (t : ℕ) → Fin (b^t) → Option (Fin m), (∀ t y, mass (f t) (some y) ≤ (m : ℝ)⁻¹) →
        (∀ K, (∑ t ∈ range K, tail t) ≤ ∑ t ∈ range K, mass (f t) none) ∧
          (Summable (fun t ↦ mass (f t) none) → (∑' t, tail t) ≤ ∑' t, mass (f t) none) := by
  intro tail; have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < b := by linarith
  have hn (t : ℕ) : 0 ≤ tail t := by dsimp [tail,mass]; positivity
  have h1 (t : ℕ) : tail t ≤ 1 := by
    apply (div_le_one (pow_pos hpos _)).mpr; exact_mod_cast (card_filter_le _ _).trans_eq
      (show (univ : Finset (Fin (b^t))).card = b^t by simp)
  have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ hb')
  have he (t : ℕ) : tail (t+k) ≤ ((b : ℝ)⁻¹)^t := by
    dsimp only [tail,mass]; rw [(counts b m (t+k) hm).2,inv_pow,← one_div,pow_add (b : ℝ)]
    apply (div_le_div_iff₀ (mul_pos (pow_pos hpos _) (pow_pos hpos _)) (pow_pos hpos _)).mpr
    rw [one_mul,mul_comm]; gcongr; exact_mod_cast (Nat.mod_lt _ hm).le.trans hk
  have hs := hgeom.summable.of_nonneg_of_le (fun t ↦ hn (t+k)) he
  have hsum : Summable tail := (summable_nat_add_iff k).mp hs
  refine ⟨hsum, ?_, fun f cap ↦ ⟨fun K ↦ sum_le_sum fun t _ ↦ optimal hb hm (f t) (cap t),
    fun h ↦ hsum.tsum_le_tsum (fun t ↦ optimal hb hm (f t) (cap t)) h⟩⟩
  rw [← hsum.sum_add_tsum_nat_add k]; apply add_le_add
  · simpa using sum_le_sum (s := range k) (fun t _ ↦ h1 t)
  · apply (hs.tsum_le_tsum he hgeom.summable).trans_eq; rw [hgeom.tsum_eq]; field_simp

/-- **Exact eventual fairness implies the competitor cap.** For a positive target and base
at least two, consider any prefix decoder that keeps published labels at every child. If each
label has limiting mass $1/m$, its partial mass at every depth is at most $1/m$. Thus the
pointwise optimum also applies directly to prefix-consistent exact uniform stopping trees,
without any finite-time fairness assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 2.2, p. 41, does not compare stopping trees. This implication uses disjoint one-digit
continuations of published prefixes and monotonicity of cylinder mass. -/
theorem optimal_tree {b m : ℕ} (hb : 1 < b) (hm : 0 < m)
    (f : (t : ℕ) → Fin (b ^ t) → Option (Fin m))
    (stay : ∀ t x d y, f t x = some y → f (t + 1) (append b t (x, d)) = some y)
    (fair : ∀ y, Tendsto (fun t ↦ mass (f t) (some y)) atTop (𝓝 (m : ℝ)⁻¹)) (t : ℕ) :
    mass (readDigit b m t) none ≤ mass (f t) none := by
  apply optimal hb hm; intro y
  have mono : Monotone (fun s ↦ mass (f s) (some y)) := by
    apply monotone_nat_of_le_succ; intro s
    let A := univ.filter (fun x ↦ f s x = some y)
    let B := univ.filter (fun x ↦ f (s+1) x = some y)
    have inc : ((A ×ˢ (univ : Finset (Fin b))).map (append b s).toEmbedding) ⊆ B := by
      intro x hx; obtain ⟨⟨z,d⟩,hz,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,stay s z d y (mem_filter.mp (mem_product.mp hz).1).2⟩
    have hc := card_le_card inc
    rw [Finset.card_map, card_product, card_univ, Fintype.card_fin] at hc
    have hB : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    change (A.card : ℝ)/_ ≤ (B.card : ℝ)/_; rw [pow_succ (b : ℝ),div_le_div_iff₀ (pow_pos hB _)
      (mul_pos (pow_pos hB _) hB)]
    have hcast : (A.card : ℝ)*b ≤ B.card := by exact_mod_cast hc
    calc
      _ = (A.card*b)*(b : ℝ)^s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcast (pow_nonneg hB.le _)
  exact mono.ge_of_tendsto (fair y) t

end MathlibExt.Probability.RecycledUniformDigits
