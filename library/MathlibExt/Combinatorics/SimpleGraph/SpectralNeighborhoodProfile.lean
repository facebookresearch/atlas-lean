/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import MathlibExt.Combinatorics.SimpleGraph.MixingBlockHitting
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Vertex expansion from forward collision mass

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6 and Lemma 4.8, pp. 85–86: the book derives one-step vertex expansion from
collision mass. Here the forward labeled walk is iterated and equality in the full profile is
characterized. -/

public section

namespace MathlibExt.Combinatorics.NeighborhoodProfile

open Finset Matrix SpectralExpander

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]

/-- **Forward matrix of a labeled directed walk.**
For finite vertex and label sets $V,L$ with decidable vertex equality, let $g(v,l)$ be the
endpoint of label $l$ at $v$. Entry $(w,v)$ is the number of labels at $v$ ending at $w$,
divided by $|L|$; parallel labels count separately. When $L$ is empty, this divides by zero,
which Lean evaluates to zero, so every entry is $0$: on a nonempty vertex set the matrix is then
not a transition matrix (the expansion theorems below assume nonempty $L$). For nonempty $L$,
multiplying a column distribution by this matrix advances it along the outgoing edges (not the
reversed edges).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Proof of Theorem 4.6, pp. 85–86: the book advances a row distribution by πM. Here the
transposed convention advances columns, with entry (w,v) counting labels from v to w divided by
the degree. -/
noncomputable abbrev forward (g : V → L → V) : Matrix V V ℝ :=
  MixingBlockHitting.transition g

/-- **Endpoints reachable in exactly a given number of labeled steps.**
From a finite vertex set $S$, take all outgoing labels at each step of the directed walk
$g:V\times L\to V$ with finite label set $L$ and decidable vertex equality. For zero steps
return $S$; for more steps retain each possible endpoint just once, regardless of multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, pp. 85–86, uses the distinct one-step out-neighborhood. Here all labels are
followed for exactly t steps, starting with S at t=0; multiplicities do not enlarge the set. -/
@[expose] def reachable (g : V → L → V) (S : Finset V) : ℕ → Finset V
  | 0 => S
  | t + 1 => (reachable g S t).biUnion (fun v ↦ univ.image (g v))

private lemma regular [Nonempty L] (g : V → L → V)
    (hg : ∀ w, ∑ v, #{l | g v l = w} = Fintype.card L) : forward g ∈ doublyStochastic ℝ V := by
  have hD : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ by
    simp only [forward, MixingBlockHitting.transition, of_apply]; positivity, ?_, ?_⟩
  · intro w
    simp only [forward, MixingBlockHitting.transition, of_apply, ← sum_div, ← Nat.cast_sum, hg,
      div_self hD]
  · intro v
    have hc := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g v) (by simp)
    simp only [card_univ] at hc
    simp only [forward, MixingBlockHitting.transition, of_apply, ← sum_div, ← Nat.cast_sum, ← hc,
      div_self hD]

private lemma outside (g : V → L → V) (S : Finset V) (x : V → ℝ) (hx : ∀ i ∉ S, x i = 0)
    (t : ℕ) : ∀ w ∉ reachable g S t, ((forward g ^ t) *ᵥ x) w = 0 := by
  induction t with
  | zero => simpa [reachable] using hx
  | succ t ih =>
    intro w hw
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    apply sum_eq_zero; intro v _
    by_cases hv : v ∈ reachable g S t
    · have he : univ.filter (fun l ↦ g v l = w) = ∅ := filter_eq_empty_iff.mpr fun l _ hl ↦
        hw (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨l, mem_univ _, hl⟩⟩)
      simp [forward, MixingBlockHitting.transition, he]
    · simp [ih v hv]

private lemma contraction_pow {P : Matrix V V ℝ} {a : ℝ} (hP : P ∈ doublyStochastic ℝ V)
    (h : IsSpectralBound P a) (t : ℕ) : IsSpectralBound (P ^ t) (a ^ t) := by
  induction t with
  | zero => intro x _; simp
  | succ t ih =>
    intro x hx
    rw [pow_succ' P, ← mulVec_mulVec]
    have hz := (sum_mulVec_of_mem_doublyStochastic (x := x)
      ((doublyStochastic ℝ V).pow_mem hP t)).trans hx
    refine (h _ hz).trans ?_
    simpa only [pow_succ' a t, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (ih x hx) (sq_nonneg a)

private abbrev E (x : V → ℝ) := ∑ v, x v ^ 2

omit [Fintype V] [DecidableEq V] in
private lemma variance (T : Finset V) (x : V → ℝ) (c : ℝ) :
    ∑ v ∈ T, (x v - c) ^ 2 = ∑ v ∈ T, x v ^ 2 - (∑ v ∈ T, x v) * (2 * c) + T.card * c ^ 2 := by
  have hv (v : V) : (x v - c) ^ 2 = x v ^ 2 - x v * (2 * c) + c ^ 2 := by ring
  simp only [hv, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]

/-- **Sharp outgoing vertex expansion and equality for every walk length.**
Let the finite nonempty vertex and label sets have sizes $N,D$ and let vertex equality be
decidable. Each vertex has $D$ labeled outgoing edges and exactly $D$ incoming edges counted with
multiplicity. Suppose the forward matrix $P$ contracts zero-sum vectors by a factor at most
$a\ge0$ in Euclidean norm. For nonempty $S$ of density $s$, put $T=\Gamma^t(S)$ for endpoints of
exactly $t$ steps. Then $|T|\ge |S|/(s+(1-s)a^{2t})$. Equality holds precisely when the forward
image of the indicator is constant $|S|/|T|$ on $T$ and $P^t$ attains the squared contraction
bound on the centered indicator. The first condition means a uniformly chosen starting vertex of
$S$ produces a uniform endpoint on $T$ (in the expander reading $a \ge 0$, though the bound and
characterization hold for every real $a$ satisfying the spectral bound).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6 and Lemma 4.8(2), pp. 85–86: the text proves the one-step bound and identifies
uniform support as the collision equality case. Here exact t-step reachability gives denominator
s+(1−s)a^(2t); equality also requires the centered indicator to attain the powered spectral
bound. -/
theorem reachable_profile [Nonempty V] [Nonempty L] (g : V → L → V)
    (hg : ∀ w, ∑ v, #{l | g v l = w} = Fintype.card L) {a : ℝ}
    (hb : IsSpectralBound (forward g) a) (S : Finset V) (hS : S.Nonempty) (t : ℕ) :
    let P := forward g ^ t
    let s := (S.card : ℝ) / Fintype.card V
    let T := reachable g S t
    let x (i : V) : ℝ := if i ∈ S then 1 else 0
    let u (i : V) := x i - s
    let b : ℝ := (S.card : ℝ) / (s + (1 - s) * (a ^ t) ^ 2)
    b ≤ T.card ∧ (b = T.card ↔ (∀ i ∈ T, (P *ᵥ x) i = S.card / T.card) ∧
      (P *ᵥ u) ⬝ᵥ (P *ᵥ u) = (a ^ t) ^ 2 * (u ⬝ᵥ u)) := by
  intro P s T x u b
  let k : ℝ := S.card
  let n : ℝ := Fintype.card V
  let r : ℝ := T.card
  let y := P *ᵥ x
  let A := (a ^ t) ^ 2
  let d := s + (1 - s) * A
  have hk : 0 < k := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := div_pos hk hn
  have hs1 : s ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_univ S))
  have hd : 0 < d := add_pos_of_pos_of_nonneg hs (mul_nonneg (by linarith) (sq_nonneg _))
  have hns : n * s = k := by change n * (k / n) = k; field_simp
  have hP : P ∈ doublyStochastic ℝ V := (doublyStochastic ℝ V).pow_mem (regular g hg) t
  have hsum : ∑ i, x i = k := by simp [x, k]
  have hxs : E x = k := by
    simpa only [E, x, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using hsum
  have hu : ∑ i, u i = 0 := by simp [u, sum_sub_distrib, hsum, ← hns, n]
  have hy : ∑ i, y i = k := (sum_mulVec_of_mem_doublyStochastic hP).trans hsum
  have hoff : ∀ i ∉ T, y i = 0 := outside g S x (fun i hi ↦ by simp [x, hi]) t
  have hmass : ∑ i ∈ T, y i = k := (sum_subset (subset_univ T) fun i _ hi ↦ hoff i hi).trans hy
  have hr : 0 < r := by
    by_contra! h
    have h0 : (T.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have hem : T = ∅ := card_eq_zero.mp (by exact_mod_cast h0)
    simp [hem] at hmass; linarith
  have hsq : ∑ i ∈ T, y i ^ 2 = E y := sum_subset (subset_univ T) fun i _ hi ↦ by simp [hoff i hi]
  have hcenter : P *ᵥ u = fun i ↦ y i - s := by
    change P *ᵥ (x - fun _ ↦ s) = _
    rw [mulVec_sub]; funext i
    simp [y, mulVec, dotProduct, ← sum_mul, sum_row_of_mem_doublyStochastic hP]
  have vi : E u = k - k * s := by
    change ∑ i, (x i - s) ^ 2 = _
    rw [variance, hsum, show (∑ i, x i ^ 2) = k from hxs, card_univ]
    change _ + n * s ^ 2 = _; linear_combination s * hns
  have vo : E (P *ᵥ u) = E y - k * s := by
    rw [hcenter]; dsimp only [E]; rw [variance, hy, card_univ]; change _ + n * s ^ 2 = _
    linear_combination s * hns
  have he := contraction_pow (regular g hg) hb t u hu
  change (P *ᵥ u) ⬝ᵥ (P *ᵥ u) ≤ A * (u ⬝ᵥ u) at he
  simp only [dotProduct, ← sq] at he ⊢
  have htop : E y ≤ k * d := by
    change E (P *ᵥ u) ≤ A * E u at he; rw [vi, vo] at he; dsimp [d]; linarith
  have htight : E y = k * d ↔ E (P *ᵥ u) = A * E u := by
    rw [vi, vo]; dsimp [d]; constructor <;> intro h <;> linarith
  let c := k / r
  have hrc : r * c = k := by dsimp only [c]; field_simp
  have hv : ∑ i ∈ T, (y i - c) ^ 2 = E y - k * c := by
    rw [variance, hmass, hsq]; change _ + r * c ^ 2 = _; linear_combination c * hrc
  have hbot : k * c ≤ E y := by
    linarith [hv.symm ▸ sum_nonneg (s := T) (fun i _ ↦ sq_nonneg (y i - c))]
  have hflat : E y = k * c ↔ ∀ i ∈ T, y i = c := by
    rw [← sub_eq_zero, ← hv, sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (y i - c)]
    simp [sub_eq_zero]
  have hcd := (mul_le_mul_iff_right₀ hk).mp (hbot.trans htop)
  have hbound : b ≤ r := by
    change k / d ≤ r
    apply (div_le_iff₀ hd).mpr; rw [← hrc]; gcongr
  have hbeq : b = r ↔ c = d := by
    change k / d = r ↔ k / r = d
    rw [div_eq_iff hd.ne']
    rw [div_eq_iff hr.ne', mul_comm d]
  refine ⟨hbound, hbeq.trans ?_⟩
  constructor
  · intro h; have hh := le_antisymm htop (h ▸ hbot)
    exact ⟨hflat.mp (hh.trans (congrArg (k * ·) h.symm)), htight.mp hh⟩
  · rintro ⟨hf, hsat⟩; exact mul_left_cancel₀ hk.ne' ((hflat.mpr hf).symm.trans (htight.mpr hsat))

/-- **One-step expansion at a density cutoff and the half-set corollary.**
On a finite nonempty vertex set of size $N$, with decidable equality and a finite nonempty
label set, let $g$ be a labeled directed walk with the same in-degree as out-degree, counting
multiplicities. Assume the forward walk has centered Euclidean contraction bound $0\le a\le1$.
For every set $S$ of density at most $\alpha\in[0,1]$, its outgoing neighborhood has at least
$|S|/(\alpha+(1-\alpha)a^2)$ vertices, interpreting zero divided by zero as zero for the empty
set. If $2|S|\le N$, the neighborhood has at least $(2-a)|S|=(1+\gamma)|S|$ vertices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.6, pp. 85–86: for 0≤a,α≤1 the expansion factor at density cutoff α is
1/(α+(1−α)a²). At half size the factor 2/(1+a²) implies the weaker bound 2−a.
This proves those one-step bounds for labeled regular directed walks, including the
empty-set convention. -/
theorem neighborhood_at_density [Nonempty V] [Nonempty L] (g : V → L → V)
    (hg : ∀ w, ∑ v, #{l | g v l = w} = Fintype.card L) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : IsSpectralBound (forward g) a) (S : Finset V) :
    (∀ α : ℝ, α ≤ 1 → (S.card : ℝ) / Fintype.card V ≤ α →
      S.card / (α + (1 - α) * a ^ 2) ≤ ((reachable g S 1).card : ℝ)) ∧
      (2 * S.card ≤ Fintype.card V → (2 - a) * S.card ≤ (reachable g S 1).card) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [reachable]
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let s := (S.card : ℝ) / Fintype.card V
  have hp : 0 < s := div_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) hn
  have hs1 : s ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_univ S))
  have hsq : 0 ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by linarith : 0 ≤ 1 + a)]
  have cut (α : ℝ) (hα : s ≤ α) :
      S.card / (α + (1 - α) * a ^ 2) ≤ ((reachable g S 1).card : ℝ) := by
    have h := (reachable_profile g hg hb S hs 1).1
    rw [pow_one] at h
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (add_pos_of_pos_of_nonneg hp
      (mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg a))) (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hα) hsq])).trans h
  refine ⟨fun α _ hα ↦ cut α hα, fun hhalf ↦ ?_⟩
  have h : s ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).mpr
    have := Nat.cast_le (α := ℝ) |>.mpr hhalf
    push_cast at this; linarith
  apply le_trans _ (cut _ h)
  apply (le_div_iff₀ (by positivity : 0 < 1 / 2 + (1 - 1 / 2) * a ^ 2)).mpr
  have hfac : (2 - a) * (1 / 2 + (1 - 1 / 2) * a ^ 2) ≤ 1 := by
    nlinarith only [mul_nonneg ha (sq_nonneg (1 - a))]
  nlinarith only [mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg S.card)]

end MathlibExt.Combinatorics.NeighborhoodProfile
