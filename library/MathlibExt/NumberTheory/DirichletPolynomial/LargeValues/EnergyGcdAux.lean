/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxEnergy
import Mathlib.Algebra.Order.Chebyshev

/-!
# The discrete fourth moment of $R_W$

This file proves the discrete fourth moment bound for the exponential sum $R_W$ of a
$1$-separated set $W$
([Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.6)][guth2024largevalues]) from the discrete second moment bound (Lemma 11.5).

For $x > 0$, $|R_W(x)|^2 = \sum_{(t_1, t_2) \in W^2} x^{i(t_1 - t_2)}$. The pairs
$(t_1, t_2)$ are sorted by the integer part $u = \lfloor t_1 - t_2 \rfloor$ of their difference
and by the dyadic size $2^j \le r(u) < 2^{j + 1}$ of the number $r(u)$ of pairs with that
integer part. Within the level $j$, ranking the pairs of each class $u$ and splitting by the
parity of $u$ cuts the level into at most $2^{j + 2}$ families, each with at most one pair per
class $u$; the differences in one family are therefore $1$-separated, and the discrete second
moment bound applies to each family. Since $2^j |U_j| \le |W|^2$ and $4^j |U_j| \le E(W)$ for the
set $U_j$ of classes of level $j$, two applications of Cauchy–Schwarz give the bound
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^4 \lessapprox |W|^4 M + M^2 E(W)
+ E(W)^{3/4} |W| T^{1/2} M$.

This route uses the discrete second moment bound for the families in place of the paper's
appeal to Heath-Brown's bound on the integer sets $U_j$, which needs a local averaging step to
remove the fractional parts of the differences.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

/-! ### Classes of pairs by the integer part of their difference -/

/-- The pairs of `W × W` whose difference has integer part `u`. -/
private def fiber (W : Finset ℝ) (u : ℤ) : Finset (ℝ × ℝ) :=
  (W ×ˢ W).filter fun q => ⌊q.1 - q.2⌋ = u

/-- The number of pairs of `W × W` whose difference has integer part `u`. -/
private def rep (W : Finset ℝ) (u : ℤ) : ℕ := (fiber W u).card

/-- The rank of a pair within its class, ordered by first coordinate. -/
private def rank (W : Finset ℝ) (p : ℝ × ℝ) : ℕ :=
  ((fiber W ⌊p.1 - p.2⌋).filter fun q => q.1 < p.1).card

/-- The dyadic level of the class of a pair. -/
private def level (W : Finset ℝ) (p : ℝ × ℝ) : ℕ := Nat.log 2 (rep W ⌊p.1 - p.2⌋)

/-- The parity of the integer part of the difference of a pair. -/
private def parity (p : ℝ × ℝ) : ℕ := (⌊p.1 - p.2⌋ % 2).toNat

/-- The classes of level `j`. -/
private def levelSet (W : Finset ℝ) (j : ℕ) : Finset ℤ :=
  ((W ×ˢ W).image fun q => ⌊q.1 - q.2⌋).filter fun u => Nat.log 2 (rep W u) = j

/-- The pairs of level `j` with rank and parity `c`. -/
private def piece (W : Finset ℝ) (j : ℕ) (c : ℕ × ℕ) : Finset (ℝ × ℝ) :=
  ((W ×ˢ W).filter fun p => level W p = j).filter fun p => (rank W p, parity p) = c

private lemma fiber_eq_of_fst {W : Finset ℝ} (hW : Separated W 1) {u : ℤ} {p q : ℝ × ℝ}
    (hp : p ∈ fiber W u) (hq : q ∈ fiber W u) (h : p.1 = q.1) : p = q := by
  obtain ⟨hpW, hpu⟩ := mem_filter.mp hp
  obtain ⟨hqW, hqu⟩ := mem_filter.mp hq
  rw [mem_product] at hpW hqW
  rw [Int.floor_eq_iff] at hpu hqu
  by_contra hne
  have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h h2)
  have h1 := hW _ hpW.2 _ hqW.2 h2
  have : |p.2 - q.2| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private lemma rep_le_card {W : Finset ℝ} (hW : Separated W 1) (u : ℤ) : rep W u ≤ W.card :=
  card_le_card_of_injOn Prod.fst (fun _ hq => (mem_product.mp (mem_filter.mp hq).1).1)
    fun _ hp _ hq h => fiber_eq_of_fst hW hp hq h

private lemma mem_fiber_self {W : Finset ℝ} {p : ℝ × ℝ} (hp : p ∈ W ×ˢ W) :
    p ∈ fiber W ⌊p.1 - p.2⌋ :=
  mem_filter.mpr ⟨hp, rfl⟩

private lemma rank_lt {W : Finset ℝ} {p : ℝ × ℝ} (hp : p ∈ W ×ˢ W) :
    rank W p < rep W ⌊p.1 - p.2⌋ :=
  card_lt_card (filter_ssubset.mpr ⟨p, mem_fiber_self hp, lt_irrefl _⟩)

private lemma rank_lt_of_lt {W : Finset ℝ} {p q : ℝ × ℝ} (hq : q ∈ W ×ˢ W)
    (hu : ⌊p.1 - p.2⌋ = ⌊q.1 - q.2⌋) (hlt : q.1 < p.1) : rank W q < rank W p := by
  unfold rank
  rw [hu]
  refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨q, ?_, ?_⟩)
  · intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hr1, hr2.trans hlt⟩
  · exact mem_filter.mpr ⟨mem_fiber_self hq, hlt⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp h).2

private lemma rank_inj {W : Finset ℝ} (hW : Separated W 1) {p q : ℝ × ℝ} (hp : p ∈ W ×ˢ W)
    (hq : q ∈ W ×ˢ W) (hu : ⌊p.1 - p.2⌋ = ⌊q.1 - q.2⌋) (hr : rank W p = rank W q) :
    p = q := by
  by_contra hne
  have h1 : p.1 ≠ q.1 := fun h =>
    hne (fiber_eq_of_fst hW (mem_fiber_self hp) (hu ▸ mem_fiber_self hq) h)
  rcases lt_or_gt_of_ne h1 with h | h
  · have := rank_lt_of_lt hp hu.symm h
    omega
  · have := rank_lt_of_lt hq hu h
    omega

private lemma mem_piece {W : Finset ℝ} {j : ℕ} {c : ℕ × ℕ} {p : ℝ × ℝ} :
    p ∈ piece W j c ↔ p ∈ W ×ˢ W ∧ level W p = j ∧ (rank W p, parity p) = c := by
  simp only [piece, mem_filter, and_assoc]

/-- Two distinct pairs of one family have differences more than $1$ apart. -/
private lemma piece_sep {W : Finset ℝ} (hW : Separated W 1) {j : ℕ} {c : ℕ × ℕ}
    {p q : ℝ × ℝ} (hp : p ∈ piece W j c) (hq : q ∈ piece W j c) (hne : p ≠ q) :
    1 < |(p.1 - p.2) - (q.1 - q.2)| := by
  obtain ⟨hpW, -, hpc⟩ := mem_piece.mp hp
  obtain ⟨hqW, -, hqc⟩ := mem_piece.mp hq
  rw [← hqc, Prod.mk.injEq] at hpc
  by_cases hu : ⌊p.1 - p.2⌋ = ⌊q.1 - q.2⌋
  · exact absurd (rank_inj hW hpW hqW hu hpc.1) hne
  have hpar : (⌊p.1 - p.2⌋ % 2).toNat = (⌊q.1 - q.2⌋ % 2).toNat := hpc.2
  have hfp := Int.floor_le (p.1 - p.2)
  have hfp' := Int.lt_floor_add_one (p.1 - p.2)
  have hfq := Int.floor_le (q.1 - q.2)
  have hfq' := Int.lt_floor_add_one (q.1 - q.2)
  have h2 : 2 ≤ ⌊p.1 - p.2⌋ - ⌊q.1 - q.2⌋ ∨ 2 ≤ ⌊q.1 - q.2⌋ - ⌊p.1 - p.2⌋ := by omega
  rcases h2 with h2 | h2
  · have h2' : (2 : ℝ) ≤ (⌊p.1 - p.2⌋ : ℝ) - ⌊q.1 - q.2⌋ := by exact_mod_cast h2
    rw [lt_abs]; left; linarith
  · have h2' : (2 : ℝ) ≤ (⌊q.1 - q.2⌋ : ℝ) - ⌊p.1 - p.2⌋ := by exact_mod_cast h2
    rw [lt_abs]; right; linarith

private lemma piece_card_le {W : Finset ℝ} (hW : Separated W 1) (j : ℕ) (c : ℕ × ℕ) :
    (piece W j c).card ≤ (levelSet W j).card := by
  refine card_le_card_of_injOn (fun p => ⌊p.1 - p.2⌋) (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨hpW, hpj, -⟩ := mem_piece.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hpW, rfl⟩, hpj⟩
  · obtain ⟨hpW, -, hpc⟩ := mem_piece.mp hp
    obtain ⟨hqW, -, hqc⟩ := mem_piece.mp hq
    rw [← hqc, Prod.mk.injEq] at hpc
    exact rank_inj hW hpW hqW h hpc.1

private lemma pow_le_rep {W : Finset ℝ} {j : ℕ} {u : ℤ} (hu : u ∈ levelSet W j) :
    2 ^ j ≤ rep W u := by
  obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu1
  have hne : rep W ⌊p.1 - p.2⌋ ≠ 0 :=
    (card_pos.mpr ⟨p, mem_fiber_self hp⟩).ne'
  rw [← hu2]
  exact Nat.pow_log_le_self 2 hne

private lemma fiber_disjoint (W : Finset ℝ) (s : Finset ℤ) :
    (s : Set ℤ).PairwiseDisjoint (fiber W) := by
  intro u _ v _ huv
  exact disjoint_filter.mpr fun q _ h1 h2 => huv (h1.symm.trans h2)

/-- The classes of level $j$ hold at least $2^j |U_j|$ pairs. -/
private lemma levelSet_card_le_sq (W : Finset ℝ) (j : ℕ) :
    2 ^ j * (levelSet W j).card ≤ W.card ^ 2 := by
  calc 2 ^ j * (levelSet W j).card = ∑ _u ∈ levelSet W j, 2 ^ j := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ levelSet W j, rep W u := sum_le_sum fun u hu => pow_le_rep hu
    _ = ((levelSet W j).biUnion (fiber W)).card := (card_biUnion (fiber_disjoint W _)).symm
    _ ≤ (W ×ˢ W).card := card_le_card (biUnion_subset.mpr fun u _ => filter_subset _ _)
    _ = W.card ^ 2 := by rw [card_product, sq]

/-- The classes of level $j$ carry at least $4^j |U_j|$ energy quadruples. -/
private lemma levelSet_card_le_energy (W : Finset ℝ) (j : ℕ) :
    (2 ^ j) ^ 2 * (levelSet W j).card ≤ energy W := by
  have hdisj : ((levelSet W j : Finset ℤ) : Set ℤ).PairwiseDisjoint
      (fun u => fiber W u ×ˢ fiber W u) := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun x hx hy => ?_
    rw [mem_product] at hx hy
    exact huv ((mem_filter.mp hx.1).2.symm.trans (mem_filter.mp hy.1).2)
  calc (2 ^ j) ^ 2 * (levelSet W j).card = ∑ _u ∈ levelSet W j, (2 ^ j) ^ 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ levelSet W j, (fiber W u ×ˢ fiber W u).card := by
        refine sum_le_sum fun u hu => ?_
        rw [card_product, ← sq]
        exact Nat.pow_le_pow_left (pow_le_rep hu) 2
    _ = ((levelSet W j).biUnion fun u => fiber W u ×ˢ fiber W u).card :=
        (card_biUnion hdisj).symm
    _ ≤ energy W := by
        unfold energy
        refine card_le_card_of_injOn (fun x => (x.1.1, x.2.2, x.1.2, x.2.1)) ?_ ?_
        · intro x hx
          obtain ⟨u, -, hx⟩ := mem_biUnion.mp hx
          obtain ⟨h1, h2⟩ := mem_product.mp hx
          obtain ⟨h1W, h1u⟩ := mem_filter.mp h1
          obtain ⟨h2W, h2u⟩ := mem_filter.mp h2
          rw [mem_product] at h1W h2W
          rw [Int.floor_eq_iff] at h1u h2u
          refine mem_filter.mpr ⟨?_, ?_⟩
          · simp only [mem_product]
            exact ⟨h1W.1, h2W.2, h1W.2, h2W.1⟩
          · rw [abs_le]; constructor <;> linarith
        · intro x _ y _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3, h4⟩ := h
          exact Prod.ext (Prod.ext h1 h3) (Prod.ext h4 h2)

/-! ### Elementary estimates -/

/-- A linear bound by a small power: if $2^n \le X$ with $X \ge 1$ then
$n + 1 \le (1 + 1/(\varepsilon \log 2)) X^{\varepsilon}$. -/
private lemma nat_add_one_le_rpow {n : ℕ} {X ε : ℝ} (hX : 1 ≤ X) (hn : (2 : ℝ) ^ n ≤ X)
    (hε : 0 < ε) : (n : ℝ) + 1 ≤ (1 + 1 / (ε * Real.log 2)) * X ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (n : ℝ) * Real.log 2 ≤ X ^ ε / ε := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) hn).trans (Real.log_le_rpow_div (by linarith) hε)
  have hX1 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h2 : (n : ℝ) ≤ 1 / (ε * Real.log 2) * X ^ ε := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc (n : ℝ) * (ε * Real.log 2) = ε * ((n : ℝ) * Real.log 2) := by ring
      _ ≤ ε * (X ^ ε / ε) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = X ^ ε := by field_simp
  nlinarith

/-- The exponent bookkeeping of one level: if $b x \le w^2$ and $b^2 x \le e$ then
$b^2 (x^2 M + x M^2 + x^{5/4} s M) \le w^4 M + M^2 e + e^{3/4} w s M$. -/
private lemma level_bound {b x w e s M : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (hM : 0 ≤ M) (h1 : b * x ≤ w ^ 2) (h2 : b ^ 2 * x ≤ e) :
    b ^ 2 * (x ^ 2 * M + x * M ^ 2 + x ^ ((5 : ℝ) / 4) * s * M) ≤
      w ^ 4 * M + M ^ 2 * e + e ^ ((3 : ℝ) / 4) * w * s * M := by
  have key : b ^ 2 * x ^ ((5 : ℝ) / 4) =
      (b ^ 2 * x) ^ ((3 : ℝ) / 4) * (b * x) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hx, Real.mul_rpow hb hx, ← Real.rpow_two b,
      ← Real.rpow_mul hb]
    have hb' : b ^ ((2 : ℝ) * (3 / 4)) * b ^ ((1 : ℝ) / 2) = b ^ (2 : ℝ) := by
      rw [← Real.rpow_add' hb (by norm_num)]; norm_num
    have hx' : x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) = x ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_add' hx (by norm_num)]; norm_num
    calc b ^ (2 : ℝ) * x ^ ((5 : ℝ) / 4)
        = (b ^ ((2 : ℝ) * (3 / 4)) * b ^ ((1 : ℝ) / 2)) *
          (x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by rw [hb', hx']
      _ = _ := by ring
  have hbx : 0 ≤ b * x := mul_nonneg hb hx
  have he : 0 ≤ e := le_trans (by positivity) h2
  have t1 : b ^ 2 * (x ^ 2 * M) ≤ w ^ 4 * M := by
    have : (b * x) ^ 2 ≤ (w ^ 2) ^ 2 := pow_le_pow_left₀ hbx h1 2
    calc b ^ 2 * (x ^ 2 * M) = (b * x) ^ 2 * M := by ring
      _ ≤ (w ^ 2) ^ 2 * M := mul_le_mul_of_nonneg_right this hM
      _ = w ^ 4 * M := by ring
  have t2 : b ^ 2 * (x * M ^ 2) ≤ M ^ 2 * e := by
    calc b ^ 2 * (x * M ^ 2) = (b ^ 2 * x) * M ^ 2 := by ring
      _ ≤ e * M ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M ^ 2 * e := by ring
  have t3 : b ^ 2 * (x ^ ((5 : ℝ) / 4) * s * M) ≤ e ^ ((3 : ℝ) / 4) * w * s * M := by
    have hA : (b ^ 2 * x) ^ ((3 : ℝ) / 4) ≤ e ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hB : (b * x) ^ ((1 : ℝ) / 2) ≤ w := by
      calc (b * x) ^ ((1 : ℝ) / 2) ≤ (w ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hbx h1 (by norm_num)
        _ = w := by
            rw [← Real.rpow_two w, ← Real.rpow_mul hw]; norm_num
    calc b ^ 2 * (x ^ ((5 : ℝ) / 4) * s * M)
        = (b ^ 2 * x ^ ((5 : ℝ) / 4)) * (s * M) := by ring
      _ = ((b ^ 2 * x) ^ ((3 : ℝ) / 4) * (b * x) ^ ((1 : ℝ) / 2)) * (s * M) := by rw [key]
      _ ≤ (e ^ ((3 : ℝ) / 4) * w) * (s * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity) (Real.rpow_nonneg he _))
            (by positivity)
      _ = e ^ ((3 : ℝ) / 4) * w * s * M := by ring
  calc b ^ 2 * (x ^ 2 * M + x * M ^ 2 + x ^ ((5 : ℝ) / 4) * s * M)
      = b ^ 2 * (x ^ 2 * M) + b ^ 2 * (x * M ^ 2) + b ^ 2 * (x ^ ((5 : ℝ) / 4) * s * M) := by
        ring
    _ ≤ _ := by linarith

/-- Cauchy–Schwarz for a finite sum of complex numbers. -/
private lemma norm_sum_sq_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ k ∈ s, z k‖ ^ 2 ≤ s.card * ∑ k ∈ s, ‖z k‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-! ### The fourth power of $R_W$ as a sum over pairs -/

private lemma expSum_mul_conj (W : Finset ℝ) {x : ℝ} (hx : 0 < x) :
    expSum W x * (starRingEnd ℂ) (expSum W x) =
      ∑ p ∈ W ×ˢ W, (x : ℂ) ^ (I * ((p.1 - p.2 : ℝ) : ℂ)) := by
  rw [expSum, map_sum, sum_mul_sum, sum_product, abs_of_pos hx]
  refine sum_congr rfl fun t₁ _ => sum_congr rfl fun t₂ _ => ?_
  rw [cpow_I_mul_conj_same hx, ofReal_sub]

private lemma norm_expSum_pow_four (W : Finset ℝ) {x : ℝ} (hx : 0 < x) :
    ‖expSum W x‖ ^ 4 = ‖∑ p ∈ W ×ˢ W, (x : ℂ) ^ (I * ((p.1 - p.2 : ℝ) : ℂ))‖ ^ 2 := by
  rw [← expSum_mul_conj W hx, norm_mul, Complex.norm_conj]
  ring

private lemma sum_eq_expSum_image {Q : Finset (ℝ × ℝ)}
    (hQ : Set.InjOn (fun p : ℝ × ℝ => p.1 - p.2) Q) {x : ℝ} (hx : 0 < x) :
    ∑ p ∈ Q, (x : ℂ) ^ (I * ((p.1 - p.2 : ℝ) : ℂ)) =
      expSum (Q.image fun p : ℝ × ℝ => p.1 - p.2) x := by
  rw [expSum, sum_image hQ, abs_of_pos hx]

private lemma piece_injOn {W : Finset ℝ} (hW : Separated W 1) (j : ℕ) (c : ℕ × ℕ) :
    Set.InjOn (fun p : ℝ × ℝ => p.1 - p.2) (piece W j c) := by
  intro p hp q hq h
  by_contra hne
  have := piece_sep hW hp hq hne
  simp only at h
  rw [h, sub_self, abs_zero] at this
  linarith

private lemma piece_image_separated {W : Finset ℝ} (hW : Separated W 1) (j : ℕ) (c : ℕ × ℕ) :
    Separated ((piece W j c).image fun p : ℝ × ℝ => p.1 - p.2) 1 := by
  intro s hs t ht hst
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  have hpq : p ≠ q := fun h => hst (by rw [h])
  exact (piece_sep hW hp hq hpq).le

/-- The pairs of `W × W` split into the families of each level. -/
private lemma sum_eq_sum_piece {W : Finset ℝ} (hW : Separated W 1) (f : ℝ × ℝ → ℂ) :
    ∑ p ∈ W ×ˢ W, f p = ∑ j ∈ range (Nat.log 2 W.card + 1),
      ∑ c ∈ range (2 ^ (j + 1)) ×ˢ range 2, ∑ p ∈ piece W j c, f p := by
  have hmaps : ∀ p ∈ W ×ˢ W, level W p ∈ range (Nat.log 2 W.card + 1) := fun p _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (rep_le_card hW _)))
  rw [← sum_fiberwise_of_maps_to (s := W ×ˢ W) (g := level W) hmaps f]
  refine sum_congr rfl fun j _ => ?_
  have hmaps' : ∀ p ∈ (W ×ˢ W).filter (fun p => level W p = j),
      (rank W p, parity p) ∈ range (2 ^ (j + 1)) ×ˢ range 2 := by
    intro p hp
    obtain ⟨hpW, hpj⟩ := mem_filter.mp hp
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩
    · calc rank W p < rep W ⌊p.1 - p.2⌋ := rank_lt hpW
        _ < 2 ^ (Nat.log 2 (rep W ⌊p.1 - p.2⌋)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
        _ = 2 ^ (j + 1) := by rw [← hpj]; rfl
    · change (⌊p.1 - p.2⌋ % 2).toNat < 2
      omega
  rw [← sum_fiberwise_of_maps_to (s := (W ×ˢ W).filter (fun p => level W p = j))
    (g := fun p => (rank W p, parity p)) hmaps' f]
  rfl

/-- Swapping a double sum with an inner finite sum. -/
private lemma sum_sum_sum_comm {ι : Type*} (S : Finset ℕ) (K : Finset ι) (g : ℕ → ℕ → ι → ℝ) :
    ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ k ∈ K, g n₁ n₂ k = ∑ k ∈ K, ∑ n₁ ∈ S, ∑ n₂ ∈ S, g n₁ n₂ k := by
  rw [sum_congr rfl fun n₁ _ => sum_comm]
  exact sum_comm

/-! ### The discrete fourth moment -/

/-- **Discrete fourth moment from the discrete second moment.** The
discrete second moment bound for $R$ implies the discrete fourth moment bound: for every
$\eta > 0$ there is $C$ such that for natural $M \ge 1$, real $T \ge M$ and every $1$-separated
finite set $W$ contained in an interval of length $T$,
$\sum_{M \le n_1, n_2 \le 2M} |R_W(n_1/n_2)|^4
\le C T^{\eta} \bigl(|W|^4 M + M^2 E(W) + E(W)^{3/4} |W| T^{1/2} M\bigr)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.6)][guth2024largevalues]. -/
public theorem discreteFourthMomentBound_of_discreteSecondMomentBound
    (h115 : DiscreteSecondMomentBound) : DiscreteFourthMomentBound := by
  intro η hη
  obtain ⟨C₂, hC₂⟩ := h115 (η / 2) (by positivity)
  set K := |C₂| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set c₁ : ℝ := 1 + 1 / (η / 4 * Real.log 2) with hc₁
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨16 * K * c₁ ^ 2 * 2 ^ η * Real.sqrt 2, fun M T T₀ W hM hMT hW hsep => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : 1 ≤ T := hM1.trans hMT
  have hT0 : 0 < T := by linarith
  set J := Nat.log 2 W.card with hJ
  set d : ℝ × ℝ → ℝ := fun p => p.1 - p.2 with hd
  set S := Icc M (2 * M) with hS
  set X : ℝ := (W.card : ℝ) with hX
  set E : ℝ := (energy W : ℝ) with hE
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  set s₂ : ℝ := (2 * T) ^ ((1 : ℝ) / 2) with hs₂
  have hs₂0 : 0 ≤ s₂ := by positivity
  -- The bound of the discrete second moment for a set of size `k`.
  set Kf : ℝ → ℝ := fun k => k ^ 2 * M + k * (M : ℝ) ^ 2 + k ^ ((5 : ℝ) / 4) * s₂ * M with hKf
  set B' : ℝ := X ^ 4 * M + (M : ℝ) ^ 2 * E + E ^ ((3 : ℝ) / 4) * X * s₂ * M with hB'
  set G : ℕ → ℕ × ℕ → ℝ → ℂ := fun j c x => expSum ((piece W j c).image d) x with hG
  set P : ℕ → Finset (ℕ × ℕ) := fun j => range (2 ^ (j + 1)) ×ˢ range 2 with hP
  have hPcard : ∀ j, ((P j).card : ℝ) = 2 ^ (j + 2) := by
    intro j
    simp only [hP, card_product, card_range]
    push_cast
    ring
  -- Step 1: the pointwise bound.
  have hpt : ∀ n₁ ∈ S, ∀ n₂ ∈ S, ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 4 ≤
      ∑ j ∈ range (J + 1), ∑ c ∈ P j,
        ((J : ℝ) + 1) * 2 ^ (j + 2) * ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 := by
    intro n₁ h₁ n₂ h₂
    have hn₁ : (0 : ℝ) < n₁ := by
      have := (mem_Icc.mp h₁).1; exact_mod_cast (show 0 < n₁ by omega)
    have hn₂ : (0 : ℝ) < n₂ := by
      have := (mem_Icc.mp h₂).1; exact_mod_cast (show 0 < n₂ by omega)
    have hx : (0 : ℝ) < (n₁ : ℝ) / n₂ := div_pos hn₁ hn₂
    rw [norm_expSum_pow_four W hx, sum_eq_sum_piece hsep]
    have hrw : ∀ j c, ∑ p ∈ piece W j c, ((((n₁ : ℝ) / n₂ : ℝ)) : ℂ) ^ (I * ((p.1 - p.2 : ℝ) : ℂ))
        = G j c ((n₁ : ℝ) / n₂) := fun j c => sum_eq_expSum_image (piece_injOn hsep j c) hx
    simp only [hrw]
    refine (norm_sum_sq_le _ _).trans ?_
    rw [card_range, mul_sum]
    push_cast
    refine sum_le_sum fun j _ => ?_
    have h1 := norm_sum_sq_le (P j) (fun c => G j c ((n₁ : ℝ) / n₂))
    rw [hPcard] at h1
    calc ((J : ℝ) + 1) * ‖∑ c ∈ P j, G j c ((n₁ : ℝ) / n₂)‖ ^ 2
        ≤ ((J : ℝ) + 1) * (2 ^ (j + 2) * ∑ c ∈ P j, ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl fun c _ => by ring
  -- Step 2: sum over `n₁, n₂` and swap the sums.
  have hsum1 : ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 4 ≤
      ∑ j ∈ range (J + 1), ∑ c ∈ P j, ((J : ℝ) + 1) * 2 ^ (j + 2) *
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 := by
    calc _ ≤ ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ j ∈ range (J + 1), ∑ c ∈ P j,
            ((J : ℝ) + 1) * 2 ^ (j + 2) * ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 :=
          sum_le_sum fun n₁ h₁ => sum_le_sum fun n₂ h₂ => hpt n₁ h₁ n₂ h₂
      _ = ∑ j ∈ range (J + 1), ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ c ∈ P j,
            ((J : ℝ) + 1) * 2 ^ (j + 2) * ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 :=
          sum_sum_sum_comm S (range (J + 1)) fun n₁ n₂ j =>
            ∑ c ∈ P j, ((J : ℝ) + 1) * 2 ^ (j + 2) * ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2
      _ = _ := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_sum_sum_comm S (P j) fun n₁ n₂ c =>
            ((J : ℝ) + 1) * 2 ^ (j + 2) * ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun n₁ _ => ?_
          rw [mul_sum]
  -- Step 3: the discrete second moment bound for each family.
  have hTη : 0 ≤ (2 * T) ^ (η / 2) := by positivity
  have hKf0 : ∀ k : ℝ, 0 ≤ k → 0 ≤ Kf k := fun k hk =>
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk _) hs₂0)
      (by positivity))
  have hfam : ∀ j c, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 ≤
      K * (2 * T) ^ (η / 2) * Kf ((levelSet W j).card : ℝ) := by
    intro j c
    set img := (piece W j c).image d with himg
    have hint : ∀ t ∈ img, t ∈ Set.Icc (-T) (-T + 2 * T) := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      obtain ⟨hpW, -, -⟩ := mem_piece.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpW
      obtain ⟨a1, a2⟩ := hW _ h1
      obtain ⟨b1, b2⟩ := hW _ h2
      constructor <;> simp only [hd] <;> linarith
    have h := hC₂ M (2 * T) (-T) img hM (by linarith) hint (piece_image_separated hsep j c)
    have hk : (img.card : ℝ) ≤ (levelSet W j).card := by
      exact_mod_cast (card_image_le.trans (piece_card_le hsep j c))
    have hk0 : (0 : ℝ) ≤ img.card := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ M := by linarith
    have hmono : Kf img.card ≤ Kf (levelSet W j).card := by
      have e1 : (img.card : ℝ) ^ 2 ≤ ((levelSet W j).card : ℝ) ^ 2 := pow_le_pow_left₀ hk0 hk 2
      have e2 : (img.card : ℝ) ^ ((5 : ℝ) / 4) ≤ ((levelSet W j).card : ℝ) ^ ((5 : ℝ) / 4) :=
        Real.rpow_le_rpow hk0 hk (by norm_num)
      have e3 : (img.card : ℝ) * (M : ℝ) ^ 2 ≤ ((levelSet W j).card : ℝ) * (M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      have e4 : (img.card : ℝ) ^ 2 * M ≤ ((levelSet W j).card : ℝ) ^ 2 * M :=
        mul_le_mul_of_nonneg_right e1 hM0
      have e5 : (img.card : ℝ) ^ ((5 : ℝ) / 4) * s₂ * M ≤
          ((levelSet W j).card : ℝ) ^ ((5 : ℝ) / 4) * s₂ * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 hs₂0) hM0
      simp only [hKf]
      linarith
    have hKfi := hKf0 _ hk0
    calc _ ≤ C₂ * (2 * T) ^ (η / 2) * Kf img.card := h
      _ ≤ K * (2 * T) ^ (η / 2) * Kf img.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hTη) hKfi
      _ ≤ K * (2 * T) ^ (η / 2) * Kf (levelSet W j).card :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg hK0 hTη)
  -- Step 4: the exponent bookkeeping of each level.
  have hlev : ∀ j, ((2 : ℝ) ^ j) ^ 2 * Kf (levelSet W j).card ≤ B' := by
    intro j
    have h1 : (2 : ℝ) ^ j * (levelSet W j).card ≤ X ^ 2 := by
      rw [hX]; exact_mod_cast levelSet_card_le_sq W j
    have h2 : ((2 : ℝ) ^ j) ^ 2 * (levelSet W j).card ≤ E := by
      rw [hE]; exact_mod_cast levelSet_card_le_energy W j
    exact level_bound (by positivity) (Nat.cast_nonneg _) hX0 hs₂0 (by positivity) h1 h2
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  have hj : ∀ j ∈ range (J + 1), ∑ c ∈ P j, ((J : ℝ) + 1) * 2 ^ (j + 2) *
        ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖G j c ((n₁ : ℝ) / n₂)‖ ^ 2 ≤
      16 * ((J : ℝ) + 1) * K * (2 * T) ^ (η / 2) * B' := by
    intro j _
    calc _ ≤ ∑ c ∈ P j, ((J : ℝ) + 1) * 2 ^ (j + 2) *
            (K * (2 * T) ^ (η / 2) * Kf (levelSet W j).card) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hfam j c) (by positivity)
      _ = 16 * ((J : ℝ) + 1) * K * (2 * T) ^ (η / 2) *
            (((2 : ℝ) ^ j) ^ 2 * Kf (levelSet W j).card) := by
          rw [sum_const, nsmul_eq_mul, hPcard]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlev j)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ0) hK0) hTη)
  have hB'0 : 0 ≤ B' :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hE0 _) hX0)
      hs₂0) (by positivity))
  have htot : ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 4 ≤
      ((J : ℝ) + 1) ^ 2 * (16 * K * (2 * T) ^ (η / 2) * B') := by
    calc _ ≤ _ := hsum1
      _ ≤ ∑ j ∈ range (J + 1), 16 * ((J : ℝ) + 1) * K * (2 * T) ^ (η / 2) * B' := sum_le_sum hj
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- Step 5: the number of levels.
  have h2J : (2 : ℝ) ^ J ≤ 2 * T := by
    rcases Nat.eq_zero_or_pos W.card with h0 | h0
    · rw [hJ, h0]; simp; linarith
    · have hc := card_le_add_one_of_separated hT0.le hW hsep
      have h' : 2 ^ J ≤ W.card := Nat.pow_log_le_self 2 h0.ne'
      have : (2 : ℝ) ^ J ≤ W.card := by exact_mod_cast h'
      linarith
  have hJc : (J : ℝ) + 1 ≤ c₁ * (2 * T) ^ (η / 4) :=
    nat_add_one_le_rpow (by linarith) h2J (by positivity)
  have hJ2 : ((J : ℝ) + 1) ^ 2 ≤ c₁ ^ 2 * (2 * T) ^ (η / 2) := by
    have e : ((2 * T) ^ (η / 4)) ^ 2 = (2 * T) ^ (η / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    calc ((J : ℝ) + 1) ^ 2 ≤ (c₁ * (2 * T) ^ (η / 4)) ^ 2 := pow_le_pow_left₀ hJ0 hJc 2
      _ = c₁ ^ 2 * (2 * T) ^ (η / 2) := by rw [mul_pow, e]
  -- Step 6: conclusion.
  have hsq : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs : s₂ = Real.sqrt 2 * T ^ ((1 : ℝ) / 2) := by
    rw [hs₂, Real.mul_rpow (by norm_num) hT0.le, Real.sqrt_eq_rpow]
  have hB : B' ≤ Real.sqrt 2 * (X ^ 4 * M + (M : ℝ) ^ 2 * E +
      E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M) := by
    have a1 : 0 ≤ X ^ 4 * M := by positivity
    have a2 : 0 ≤ (M : ℝ) ^ 2 * E := by positivity
    calc B' = X ^ 4 * M + (M : ℝ) ^ 2 * E +
          Real.sqrt 2 * (E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M) := by
          rw [hB', hs]; ring
      _ ≤ Real.sqrt 2 * (X ^ 4 * M) + Real.sqrt 2 * ((M : ℝ) ^ 2 * E) +
          Real.sqrt 2 * (E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M) := by
          have := le_mul_of_one_le_left a1 hsq
          have := le_mul_of_one_le_left a2 hsq
          linarith
      _ = _ := by ring
  have h2T : (2 * T) ^ (η / 2) * (2 * T) ^ (η / 2) = 2 ^ η * T ^ η := by
    rw [← Real.rpow_add (by positivity), add_halves, Real.mul_rpow (by norm_num) hT0.le]
  have hfac : 0 ≤ 16 * K * c₁ ^ 2 * 2 ^ η * T ^ η := by
    have : 0 ≤ T ^ η := by positivity
    have : 0 ≤ (2 : ℝ) ^ η := by positivity
    have : 0 ≤ 16 * K := by linarith
    positivity
  calc _ ≤ ((J : ℝ) + 1) ^ 2 * (16 * K * (2 * T) ^ (η / 2) * B') := htot
    _ ≤ (c₁ ^ 2 * (2 * T) ^ (η / 2)) * (16 * K * (2 * T) ^ (η / 2) * B') :=
        mul_le_mul_of_nonneg_right hJ2 (mul_nonneg (mul_nonneg (by linarith) hTη) hB'0)
    _ = 16 * K * c₁ ^ 2 * ((2 * T) ^ (η / 2) * (2 * T) ^ (η / 2)) * B' := by ring
    _ = 16 * K * c₁ ^ 2 * 2 ^ η * T ^ η * B' := by rw [h2T]; ring
    _ ≤ 16 * K * c₁ ^ 2 * 2 ^ η * T ^ η * (Real.sqrt 2 * (X ^ 4 * M + (M : ℝ) ^ 2 * E +
          E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M)) := mul_le_mul_of_nonneg_left hB hfac
    _ = _ := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
