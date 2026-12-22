/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Common minimum of the $n$-Lagrange and $n$-Markoff spectra

Theorem `MetaMathlibExt.exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum` shows that for every
$n \ge 1$ the $n$-Lagrange spectrum and the $n$-Markoff spectrum have a common least element.

The proof works with real binary quadratic forms $F(s, t) = a s^2 + b s t + c t^2$ of
discriminant $b^2 - 4ac = 1$ and the weighted bound $\gcd(t, n) \le M \, |F(s, t)|$ on all
nonzero integer vectors. A pair of distinct irrationals is the same as such a form with
irrational roots, and the least admissible $M$ is $\mu_n$. Every $\lambda_n(\xi)$ is at most
$\mu_n(\xi, \xi')$, and every finite $\lambda_n(\xi)$ is an admissible bound for a limit of
reduced transforms of the degenerate form $t (s - t \xi)$. Dirichlet's theorem, a reduction
step and Bolzano–Weierstrass, together with a pigeonhole argument on residues modulo $n$,
show that the infimum of all admissible bounds is attained.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

section Helpers

/-- Value of the form with coefficients `F` at an integer vector. -/
private def ev (F : ℝ × ℝ × ℝ) (u : ℤ × ℤ) : ℝ :=
  F.1 * (u.1 : ℝ) ^ 2 + F.2.1 * u.1 * u.2 + F.2.2 * (u.2 : ℝ) ^ 2

/-- Discriminant of the form with coefficients `F`. -/
private def disc (F : ℝ × ℝ × ℝ) : ℝ := F.2.1 ^ 2 - 4 * F.1 * F.2.2

/-- The integer matrix `[[p, x], [q, y]]` acting on column vectors. -/
private def act (p x q y : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (p * u.1 + x * u.2, q * u.1 + y * u.2)

/-- Coefficients of the form `F ∘ [[p, x], [q, y]]`. -/
private def tf (F : ℝ × ℝ × ℝ) (p x q y : ℤ) : ℝ × ℝ × ℝ :=
  (ev F (p, q), 2 * F.1 * p * x + F.2.1 * (p * y + x * q) + 2 * F.2.2 * q * y, ev F (x, y))

/-- A form of discriminant one with the weighted lower bound `gcd(t, n) ≤ M |F(s, t)|`. -/
private def Good (n : ℕ) (M : ℝ) (F : ℝ × ℝ × ℝ) : Prop :=
  disc F = 1 ∧ ∀ u : ℤ × ℤ, u ≠ 0 → (Int.gcd u.2 n : ℝ) ≤ M * |ev F u|

private lemma ev_tf (F : ℝ × ℝ × ℝ) (p x q y : ℤ) (u : ℤ × ℤ) :
    ev (tf F p x q y) u = ev F (act p x q y u) := by
  simp only [ev, tf, act]
  push_cast
  ring

private lemma disc_tf (F : ℝ × ℝ × ℝ) (p x q y : ℤ) :
    disc (tf F p x q y) = disc F * ((p * y - x * q : ℤ) : ℝ) ^ 2 := by
  simp only [disc, tf, ev]
  push_cast
  ring

private lemma act_ne_zero {p x q y : ℤ} (h : p * y - x * q = 1) {u : ℤ × ℤ} (hu : u ≠ 0) :
    act p x q y u ≠ 0 := by
  intro h0
  apply hu
  simp only [act, Prod.mk_eq_zero] at h0
  obtain ⟨h1, h2⟩ := h0
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_zero]
    linear_combination y * h1 - x * h2 - u.1 * h
  · rw [Prod.snd_zero]
    linear_combination p * h2 - q * h1 - u.2 * h

private lemma act_inv {p x q y : ℤ} (h : p * y - x * q = 1) (v : ℤ × ℤ) :
    act p x q y (act y (-x) (-q) p v) = v := by
  simp only [act]
  exact Prod.ext (by linear_combination v.1 * h) (by linear_combination v.2 * h)

private lemma one_le_gcd {n : ℕ} (hn : 1 ≤ n) (t : ℤ) : (1 : ℝ) ≤ Int.gcd t n := by
  have : 0 < Int.gcd t n := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (by omega : n ≠ 0))
  exact_mod_cast this

private lemma gcd_congr {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = b) :
    Int.gcd a n = Int.gcd b n := by
  have hm := (ZMod.intCast_eq_intCast_iff a b n).mp h
  unfold Int.ModEq at hm
  rw [← Int.gcd_emod a, hm, Int.gcd_emod]

private lemma good_pos {n : ℕ} (hn : 1 ≤ n) {M : ℝ} {F : ℝ × ℝ × ℝ} (h : Good n M F) :
    0 < M := by
  have h1 := h.2 (1, 0) (by simp)
  have h2 := one_le_gcd hn ((1, 0) : ℤ × ℤ).2
  by_contra hM
  nlinarith [abs_nonneg (ev F (1, 0))]

private lemma abs_c_le {F : ℝ × ℝ × ℝ} (hd : disc F = 1) (ha : F.1 ≠ 0) :
    |F.2.2| ≤ (F.2.1 ^ 2 + 1) / (4 * |F.1|) := by
  rw [le_div_iff₀ (by positivity)]
  have h4 : 4 * F.1 * F.2.2 = F.2.1 ^ 2 - 1 := by unfold disc at hd; linarith
  have h2 : |F.2.2| * (4 * |F.1|) = |F.2.1 ^ 2 - 1| := by
    rw [← h4, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [h2]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg F.2.1], by nlinarith [sq_nonneg F.2.1]⟩

/-- Shift the second column so that the middle coefficient is at most the first one. -/
private lemma reduce {F : ℝ × ℝ × ℝ} {p q : ℤ} (hpq : IsCoprime p q) (ha : ev F (p, q) ≠ 0) :
    ∃ x y : ℤ, p * y - x * q = 1 ∧ |(tf F p x q y).2.1| ≤ |ev F (p, q)| := by
  obtain ⟨m, l, hml⟩ := hpq
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |-(tf F p (-l) q m).2.1 / (2 * ev F (p, q)) - j| ≤ 1 / 2 :=
    ⟨_, abs_sub_round _⟩
  refine ⟨-l + j * p, m + j * q, by linear_combination hml, ?_⟩
  have key : (tf F p (-l + j * p) q (m + j * q)).2.1 =
      (tf F p (-l) q m).2.1 + 2 * ev F (p, q) * j := by
    simp only [tf, ev]
    push_cast
    ring
  have e : (tf F p (-l) q m).2.1 + 2 * ev F (p, q) * j =
      -(2 * ev F (p, q)) * (-(tf F p (-l) q m).2.1 / (2 * ev F (p, q)) - j) := by
    field_simp
    ring
  rw [key, e, abs_mul, abs_neg, abs_mul, abs_two]
  nlinarith [abs_nonneg (ev F (p, q))]

private lemma dirichlet_coprime (ξ : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ N ∧ IsCoprime p q ∧ |q * ξ - p| ≤ 1 / (N + 1) := by
  obtain ⟨j, k, hk, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ hN
  have hg : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right _ hk.ne'
  obtain ⟨g, j', k', hg0, hco, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hk' : 0 < k' := by
    by_contra h
    nlinarith
  refine ⟨j', k', hk', by nlinarith, Int.isCoprime_iff_gcd_eq_one.mpr hco, ?_⟩
  have e : ((k' * g : ℤ) : ℝ) * ξ - ((j' * g : ℤ) : ℝ) = g * (k' * ξ - j') := by
    push_cast
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)] at hjk
  exact (le_mul_of_one_le_left (abs_nonneg _) hgR).trans hjk

private lemma sep {ξ : ℝ} (hξ : Irrational ξ) (B : ℕ) :
    ∃ c > 0, ∀ w1 w2 : ℤ, w2 ≠ 0 → |w2| ≤ B → c ≤ |(w1 : ℝ) - ξ * w2| := by
  induction B with
  | zero =>
    refine ⟨1, one_pos, fun w1 w2 h0 hB => absurd ?_ h0⟩
    exact abs_nonpos_iff.mp (by simpa using hB)
  | succ B ih =>
    obtain ⟨c, hc, hcB⟩ := ih
    have irr : Irrational (ξ * ((B + 1 : ℕ) : ℝ)) := hξ.mul_natCast (Nat.succ_ne_zero B)
    have hd : 0 < |ξ * ((B + 1 : ℕ) : ℝ) - round (ξ * ((B + 1 : ℕ) : ℝ))| :=
      abs_pos.mpr (sub_ne_zero.mpr (irr.ne_int _))
    refine ⟨min c _, lt_min hc hd, fun w1 w2 h0 hB => ?_⟩
    by_cases hle : |w2| ≤ B
    · exact (min_le_left _ _).trans (hcB w1 w2 h0 hle)
    · apply (min_le_right _ _).trans
      have hB' : |w2| = ((B + 1 : ℕ) : ℤ) :=
        le_antisymm hB (by push_cast; exact Int.add_one_le_iff.mpr (not_le.mp hle))
      rcases (abs_eq (by positivity)).mp hB' with h | h
      · calc _ ≤ |ξ * ((B + 1 : ℕ) : ℝ) - w1| := round_le _ w1
          _ = |(w1 : ℝ) - ξ * w2| := by
            rw [abs_sub_comm, h]
            push_cast
            ring_nf
      · calc _ ≤ |ξ * ((B + 1 : ℕ) : ℝ) - ((-w1 : ℤ) : ℝ)| := round_le _ (-w1)
          _ = |(w1 : ℝ) - ξ * w2| := by
            rw [h]
            push_cast
            congr 1
            ring

private lemma golden_ne_zero {s t : ℤ} (h : (s, t) ≠ 0) : (s : ℝ) ^ 2 - s * t - t ^ 2 ≠ 0 := by
  intro h0
  have hf : ((s : ℝ) - t * Real.goldenRatio) * (s - t * Real.goldenConj) = 0 := by
    linear_combination h0 - (s : ℝ) * t * Real.goldenRatio_add_goldenConj +
      (t : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj
  by_cases ht : t = 0
  · subst ht
    apply h
    have : (s : ℝ) = 0 := by simpa using hf
    simp only [Int.cast_eq_zero] at this
    simp [this]
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rcases mul_eq_zero.mp hf with h1 | h1
  · exact (irrational_iff_ne_rational _).mp Real.goldenRatio_irrational s t ht
      (by rw [eq_div_iff htR]; linear_combination -h1)
  · exact (irrational_iff_ne_rational _).mp Real.goldenConj_irrational s t ht
      (by rw [eq_div_iff htR]; linear_combination -h1)

private lemma golden_good {n : ℕ} (hn : 1 ≤ n) :
    Good n (n * √5) (1 / √5, -1 / √5, -1 / √5) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have h55 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [disc]
    field_simp
    linarith
  · have hm := golden_ne_zero (s := u.1) (t := u.2) hu
    have hm1 : (1 : ℝ) ≤ |(u.1 : ℝ) ^ 2 - u.1 * u.2 - u.2 ^ 2| := by
      have hz : u.1 ^ 2 - u.1 * u.2 - u.2 ^ 2 ≠ 0 := by
        intro hz
        apply hm
        exact_mod_cast hz
      have := Int.one_le_abs hz
      exact_mod_cast this
    have hev : ev (1 / √5, -1 / √5, -1 / √5) u =
        ((u.1 : ℝ) ^ 2 - u.1 * u.2 - u.2 ^ 2) / √5 := by
      simp only [ev]
      field_simp
      ring
    have hg : (Int.gcd u.2 n : ℝ) ≤ n := by
      have : Int.gcd u.2 n ≤ n := Nat.gcd_le_right _ (by omega)
      exact_mod_cast this
    rw [hev, abs_div, abs_of_pos h5]
    have hn' : (0 : ℝ) ≤ n := by positivity
    calc (Int.gcd u.2 n : ℝ) ≤ n * 1 := by linarith
      _ ≤ n * |(u.1 : ℝ) ^ 2 - u.1 * u.2 - u.2 ^ 2| := mul_le_mul_of_nonneg_left hm1 hn'
      _ = n * √5 * (|(u.1 : ℝ) ^ 2 - u.1 * u.2 - u.2 ^ 2| / √5) := by
        field_simp

/-- Compactness: bounded reduced transforms with an eventual weighted bound have a limit form. -/
private lemma compact_step {n : ℕ} (hn : 1 ≤ n) {M R : ℝ} (G : ℕ → ℝ × ℝ × ℝ)
    (p x q y : ℕ → ℤ) (hdet : ∀ k, p k * y k - x k * q k = 1)
    (hdisc : ∀ k, disc (G k) = 1) (hbd : ∀ k, G k ∈ Set.Icc (-R, -R, -R) (R, R, R))
    (hineq : ∀ u : ℤ × ℤ, u ≠ 0 → ∀ ε > 0, ∀ᶠ k in atTop,
      (Int.gcd (q k * u.1 + y k * u.2) n : ℝ) ≤ (M + ε) * |ev (G k) u|) :
    ∃ F, Good n M F := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber
    (fun k => ((q k : ZMod n), (y k : ZMod n)))
  have hr' : {k : ℕ | ((q k : ZMod n), (y k : ZMod n)) = r}.Infinite :=
    Set.infinite_coe_iff.mp hr
  obtain ⟨ψ, hψ, hψr⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr hr')
  obtain ⟨H, -, φ, hφ, hT⟩ := tendsto_subseq_of_bounded (x := G ∘ ψ)
    (Metric.isBounded_Icc (-R, -R, -R) (R, R, R)) (fun k => hbd (ψ k))
  have hθ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  have hres : ∀ j, ((q (ψ (φ j)) : ZMod n), (y (ψ (φ j)) : ZMod n)) =
      ((q (ψ (φ 0)) : ZMod n), (y (ψ (φ 0)) : ZMod n)) := fun j =>
    (show _ = r from hψr (φ j)).trans (show _ = r from hψr (φ 0)).symm
  have hcont_disc : Continuous disc := by unfold disc; fun_prop
  have hdH : disc H = 1 := by
    have h1 := (hcont_disc.tendsto H).comp hT
    have h2 : (disc ∘ ((G ∘ ψ) ∘ φ)) = fun _ => (1 : ℝ) := funext fun j => hdisc _
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hev : ∀ u : ℤ × ℤ, Continuous fun F : ℝ × ℝ × ℝ => ev F u := fun u => by
    unfold ev; fun_prop
  have hH : ∀ u : ℤ × ℤ, u ≠ 0 →
      (Int.gcd (q (ψ (φ 0)) * u.1 + y (ψ (φ 0)) * u.2) n : ℝ) ≤ M * |ev H u| := by
    intro u hu
    have hlim : Tendsto (fun j => ev (G (ψ (φ j))) u) atTop (𝓝 (ev H u)) :=
      ((hev u).tendsto H).comp hT
    have hε : ∀ ε > 0,
        (Int.gcd (q (ψ (φ 0)) * u.1 + y (ψ (φ 0)) * u.2) n : ℝ) ≤ (M + ε) * |ev H u| := by
      intro ε hε
      refine ge_of_tendsto ((hlim.abs).const_mul (M + ε)) ?_
      filter_upwards [hθ.tendsto_atTop.eventually (hineq u hu ε hε)] with j hj
      have hg : Int.gcd (q (ψ (φ j)) * u.1 + y (ψ (φ j)) * u.2) n =
          Int.gcd (q (ψ (φ 0)) * u.1 + y (ψ (φ 0)) * u.2) n := by
        apply gcd_congr
        have := hres j
        simp only [Prod.mk.injEq] at this
        push_cast
        rw [this.1, this.2]
      rw [← hg]
      exact hj
    refine le_of_forall_pos_le_add fun ε hε' => ?_
    have h1 := hε (ε / (|ev H u| + 1)) (by positivity)
    have h2 : ε / (|ev H u| + 1) * |ev H u| ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (ev H u)]
    nlinarith
  obtain ⟨a0, b0, c0, d0, hdet0, -, -, hc0, hd0⟩ : ∃ a0 b0 c0 d0 : ℤ, a0 * d0 - b0 * c0 = 1 ∧
      a0 = p (ψ (φ 0)) ∧ b0 = x (ψ (φ 0)) ∧ c0 = q (ψ (φ 0)) ∧ d0 = y (ψ (φ 0)) :=
    ⟨_, _, _, _, hdet _, rfl, rfl, rfl, rfl⟩
  rw [← hc0, ← hd0] at hH
  have hdet' : d0 * a0 - (-b0) * (-c0) = 1 := by linear_combination hdet0
  refine ⟨tf H d0 (-b0) (-c0) a0, ?_, fun v hv => ?_⟩
  · rw [disc_tf, hdH, hdet']
    norm_num
  · have hu := act_ne_zero hdet' hv
    have hv2 : c0 * (act d0 (-b0) (-c0) a0 v).1 + d0 * (act d0 (-b0) (-c0) a0 v).2 = v.2 :=
      congrArg Prod.snd (act_inv hdet0 v)
    rw [ev_tf, ← hv2]
    exact hH _ hu

/-- Reduction of a good form to bounded coefficients by a unimodular change of variables. -/
private lemma reduce_good {n : ℕ} (hn : 1 ≤ n) {M : ℝ} {F : ℝ × ℝ × ℝ} (h : Good n M F) :
    ∃ p x q y : ℤ, p * y - x * q = 1 ∧ |(tf F p x q y).1| ≤ 2 ∧ |(tf F p x q y).2.1| ≤ 2 ∧
      |(tf F p x q y).2.2| ≤ 5 * M / 4 := by
  obtain ⟨hd, hg⟩ := h
  have hM := good_pos hn ⟨hd, hg⟩
  have hlow : ∀ u : ℤ × ℤ, u ≠ 0 → 1 ≤ M * |ev F u| := fun u hu =>
    (one_le_gcd hn u.2).trans (hg u hu)
  have ha : F.1 ≠ 0 := by
    intro h0
    have := hlow (1, 0) (by simp)
    simp [ev, h0] at this
    linarith
  set N : ℕ := ⌈|F.1|⌉₊ + 1 with hN
  obtain ⟨p, q, hq, hqN, hco, hpq⟩ :=
    dirichlet_coprime ((1 - F.2.1) / (2 * F.1)) (N := N) (by omega)
  set e : ℝ := q * ((1 - F.2.1) / (2 * F.1)) - p with he
  have hev : ev F (p, q) = F.1 * e ^ 2 - e * q := by
    have h4 : F.2.2 = (F.2.1 ^ 2 - 1) / (4 * F.1) := by
      unfold disc at hd
      field_simp
      linarith
    simp only [ev, he, h4]
    field_simp
    ring
  have hNR : |F.1| ≤ N := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil |F.1|]
  have hqR : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have heN : |e| * (N + 1) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hpq
  have hup : |ev F (p, q)| ≤ 2 := by
    rw [hev]
    have h1 : |F.1 * e ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]
      nlinarith [abs_nonneg e, abs_nonneg F.1]
    have h2 : |e * q| ≤ 1 := by
      rw [abs_mul, abs_of_pos hq0]
      nlinarith [abs_nonneg e]
    calc _ ≤ |F.1 * e ^ 2| + |e * q| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hlo := hlow (p, q) (by simp [hq.ne'])
  have hne : ev F (p, q) ≠ 0 := by
    intro h0
    rw [h0] at hlo
    simp at hlo
    linarith
  obtain ⟨x, y, hdet, hb⟩ := reduce hco hne
  refine ⟨p, x, q, y, hdet, hup, hb.trans hup, ?_⟩
  have hd' : disc (tf F p x q y) = 1 := by
    rw [disc_tf, hd, hdet]
    norm_num
  have hc := abs_c_le hd' hne
  have hb2 : (tf F p x q y).2.1 ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (tf F p x q y).2.1, hb.trans hup]
  have hpos : 0 < |ev F (p, q)| := abs_pos.mpr hne
  calc _ ≤ ((tf F p x q y).2.1 ^ 2 + 1) / (4 * |(tf F p x q y).1|) := hc
    _ ≤ 5 / (4 * |ev F (p, q)|) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 5 * M / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith

/-- The infimum of the admissible bounds is admissible. -/
private lemma good_inf {n : ℕ} (hn : 1 ≤ n) (hne : {M : ℝ | ∃ F, Good n M F}.Nonempty) :
    ∃ F, Good n (sInf {M : ℝ | ∃ F, Good n M F}) F := by
  set S := {M : ℝ | ∃ F, Good n M F} with hS
  have hbdd : BddBelow S := ⟨0, fun M ⟨_, hF⟩ => (good_pos hn hF).le⟩
  have hβ0 : 0 ≤ sInf S := le_csInf hne fun M ⟨_, hF⟩ => (good_pos hn hF).le
  have hex : ∀ k : ℕ, ∃ M ∈ S, M < sInf S + 1 / (k + 1) := fun k =>
    exists_lt_of_csInf_lt hne (by linarith [(by positivity : (0 : ℝ) < 1 / (k + 1))])
  choose M hMS hMlt using hex
  have hMge : ∀ k, sInf S ≤ M k := fun k => csInf_le hbdd (hMS k)
  choose F hF using hMS
  choose p x q y hdet h1 h2 h3 using fun k => reduce_good hn (hF k)
  refine compact_step hn (R := 2 + 2 * (sInf S + 1)) (fun k => tf (F k) (p k) (x k) (q k) (y k))
    p x q y hdet (fun k => ?_) (fun k => ?_) ?_
  · rw [disc_tf, (hF k).1, hdet]
    norm_num
  · have hMk : M k ≤ sInf S + 1 := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      linarith [hMlt k]
    have a1 := abs_le.mp (h1 k)
    have a2 := abs_le.mp (h2 k)
    have a3 := abs_le.mp (h3 k)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> dsimp only <;> nlinarith
  · intro u hu ε hε
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop k0] with k hk
    have hMk : M k ≤ sInf S + ε := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((k0 : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hk 1
      linarith [hMlt k]
    have hg := (hF k).2 _ (act_ne_zero (hdet k) hu)
    rw [← ev_tf] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hMk (abs_nonneg _))

private lemma mem_box {F : ℝ × ℝ × ℝ} {R : ℝ} (h1 : |F.1| ≤ R) (h2 : |F.2.1| ≤ R)
    (h3 : |F.2.2| ≤ R) : F ∈ Set.Icc (-R, -R, -R) (R, R, R) := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨c1, c2⟩ := abs_le.mp h3
  exact ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩

private lemma abs_ev_le {F : ℝ × ℝ × ℝ} {R : ℝ} (hF : F ∈ Set.Icc (-R, -R, -R) (R, R, R))
    (u : ℤ × ℤ) :
    |ev F u| ≤ R * ((u.1 : ℝ) ^ 2 + |(u.1 : ℝ)| * |(u.2 : ℝ)| + (u.2 : ℝ) ^ 2) := by
  obtain ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩ := hF
  have ha : |F.1| ≤ R := abs_le.mpr ⟨a1, a2⟩
  have hb : |F.2.1| ≤ R := abs_le.mpr ⟨b1, b2⟩
  have hc : |F.2.2| ≤ R := abs_le.mpr ⟨c1, c2⟩
  calc |ev F u| ≤ |F.1 * (u.1 : ℝ) ^ 2| + |F.2.1 * u.1 * u.2| + |F.2.2 * (u.2 : ℝ) ^ 2| :=
        abs_add_three _ _ _
    _ = |F.1| * (u.1 : ℝ) ^ 2 + |F.2.1| * (|(u.1 : ℝ)| * |(u.2 : ℝ)|) +
        |F.2.2| * (u.2 : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u.1 : ℝ)),
        abs_of_nonneg (sq_nonneg (u.2 : ℝ))]
      ring
    _ ≤ R * (u.1 : ℝ) ^ 2 + R * (|(u.1 : ℝ)| * |(u.2 : ℝ)|) + R * (u.2 : ℝ) ^ 2 := by
      gcongr
    _ = _ := by ring

/-- A good form has irrational roots and comes from a pair of distinct irrationals. -/
private lemma pair_of_good {n : ℕ} (hn : 1 ≤ n) {M : ℝ} {F : ℝ × ℝ × ℝ} (h : Good n M F) :
    ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
      (∀ u : ℤ × ℤ, ev F u = F.1 * ((u.1 : ℝ) - u.2 * ξ) * ((u.1 : ℝ) - u.2 * ξ')) ∧
      F.1 * (ξ - ξ') = 1 := by
  obtain ⟨hd, hg⟩ := h
  have hlow : ∀ u : ℤ × ℤ, u ≠ 0 → ev F u ≠ 0 := fun u hu h0 => by
    have := (one_le_gcd hn u.2).trans (hg u hu)
    rw [h0] at this
    simp at this
    linarith
  have ha : F.1 ≠ 0 := by
    have := hlow (1, 0) (by simp)
    simpa [ev] using this
  have hfac : ∀ u : ℤ × ℤ, ev F u = F.1 * ((u.1 : ℝ) - u.2 * ((1 - F.2.1) / (2 * F.1))) *
      ((u.1 : ℝ) - u.2 * ((-1 - F.2.1) / (2 * F.1))) := by
    intro u
    have h4 : F.2.2 = (F.2.1 ^ 2 - 1) / (4 * F.1) := by
      unfold disc at hd
      field_simp
      linarith
    simp only [ev, h4]
    field_simp
    ring
  have hirr : ∀ ζ : ℝ, (∀ u : ℤ × ℤ, (u.1 : ℝ) - u.2 * ζ = 0 → ev F u = 0) → Irrational ζ := by
    rintro ζ hζ ⟨r, hr⟩
    have hd0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    apply hlow (r.num, (r.den : ℤ)) (fun h0 => r.den_nz (by simpa using congrArg Prod.snd h0))
    apply hζ
    simp only [Int.cast_natCast]
    rw [← hr, Rat.cast_def]
    field_simp
    ring
  refine ⟨_, _, hirr _ (fun u hu => by rw [hfac u, hu]; ring),
    hirr _ (fun u hu => by rw [hfac u, hu]; ring), fun h => ?_, hfac, ?_⟩
  · field_simp at h
    linarith
  · field_simp
    ring

private lemma markoff_le {n : ℕ} {M : ℝ} {F : ℝ × ℝ × ℝ} (h : Good n M F) (hM : 0 < M)
    {ξ ξ' : ℝ}
    (hev : ∀ u : ℤ × ℤ, ev F u = F.1 * ((u.1 : ℝ) - u.2 * ξ) * ((u.1 : ℝ) - u.2 * ξ'))
    (ha : F.1 * (ξ - ξ') = 1) : nMarkoffApproximability n ξ ξ' ≤ M := by
  unfold nMarkoffApproximability
  refine iSup_le fun st => EReal.coe_le_coe_iff.mpr ?_
  have hg := h.2 st.1 st.2
  rw [hev] at hg
  have h1 : |F.1| * |ξ - ξ'| = 1 := by rw [← abs_mul, ha, abs_one]
  rcases eq_or_ne (|(st.1.1 : ℝ) - st.1.2 * ξ| * |(st.1.1 : ℝ) - st.1.2 * ξ'|) 0 with h0 | h0
  · rw [h0, div_zero]
    exact hM.le
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    rw [abs_mul, abs_mul] at hg
    calc (Int.gcd st.1.2 n : ℝ) * |ξ - ξ'| ≤ M * (|F.1| * |(st.1.1 : ℝ) - st.1.2 * ξ| *
          |(st.1.1 : ℝ) - st.1.2 * ξ'|) * |ξ - ξ'| :=
          mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = M * (|(st.1.1 : ℝ) - st.1.2 * ξ| * |(st.1.1 : ℝ) - st.1.2 * ξ'|) *
          (|F.1| * |ξ - ξ'|) := by ring
      _ = _ := by rw [h1, mul_one]

/-- The form attached to a pair of distinct reals. -/
private noncomputable def formOf (ξ ξ' : ℝ) : ℝ × ℝ × ℝ :=
  (1 / (ξ - ξ'), -(ξ + ξ') / (ξ - ξ'), ξ * ξ' / (ξ - ξ'))

private lemma lin_ne_zero {ξ : ℝ} (hξ : Irrational ξ) {u : ℤ × ℤ} (hu : u ≠ 0) :
    (u.1 : ℝ) - u.2 * ξ ≠ 0 := by
  intro h0
  by_cases ht : u.2 = 0
  · apply hu
    have : (u.1 : ℝ) = 0 := by simpa [ht] using h0
    exact Prod.ext (by exact_mod_cast this) ht
  · exact (irrational_iff_ne_rational ξ).mp hξ u.1 u.2 ht
      (by rw [eq_div_iff (by exact_mod_cast ht)]; linear_combination -h0)

private lemma good_of_markoff {n : ℕ} {ξ ξ' : ℝ} (hξ : Irrational ξ) (hξ' : Irrational ξ')
    (hne : ξ ≠ ξ') {M : ℝ} (hM : nMarkoffApproximability n ξ ξ' ≤ M) :
    Good n M (formOf ξ ξ') := by
  have hs : ξ - ξ' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨by simp only [disc, formOf]; field_simp; ring, fun u hu => ?_⟩
  have hev : ev (formOf ξ ξ') u =
      ((u.1 : ℝ) - u.2 * ξ) * ((u.1 : ℝ) - u.2 * ξ') / (ξ - ξ') := by
    simp only [ev, formOf]
    field_simp
    ring
  have hA := lin_ne_zero hξ hu
  have hB := lin_ne_zero hξ' hu
  have hterm := (le_iSup (fun st : {p : ℤ × ℤ // p ≠ 0} =>
    ((((Int.gcd st.1.2 n : ℝ) * |ξ - ξ'| /
      (|(st.1.1 : ℝ) - st.1.2 * ξ| * |(st.1.1 : ℝ) - st.1.2 * ξ'|) : ℝ)) : EReal)) ⟨u, hu⟩).trans hM
  have hterm' := EReal.coe_le_coe_iff.mp hterm
  rw [div_le_iff₀ (by positivity)] at hterm'
  rw [hev, abs_div, abs_mul, ← mul_div_assoc, le_div_iff₀ (abs_pos.mpr hs)]
  linarith

private lemma comap_neBot (ξ : ℝ) : (comap ((↑) : ℚ → ℝ) (𝓝[≠] ξ)).NeBot := by
  rw [comap_neBot_iff]
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : ξ < ξ + ε)
  refine ⟨r, hball ⟨?_, hr1.ne'⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma lagrange_nonneg (n : ℕ) (ξ : ℝ) : 0 ≤ nLagrangeApproximability n ξ := by
  have := comap_neBot ξ
  unfold nLagrangeApproximability
  exact le_limsup_of_frequently_le
    (Frequently.of_forall fun q => EReal.coe_nonneg.mpr (by positivity))

private lemma markoff_nonneg (n : ℕ) (ξ ξ' : ℝ) : 0 ≤ nMarkoffApproximability n ξ ξ' := by
  unfold nMarkoffApproximability
  exact le_iSup_of_le ⟨(1, 0), by simp⟩ (EReal.coe_nonneg.mpr (by positivity))

private lemma lagrange_le {n : ℕ} {M : ℝ} {F : ℝ × ℝ × ℝ} (h : Good n M F) {ξ ξ' : ℝ}
    (hev : ∀ u : ℤ × ℤ, ev F u = F.1 * ((u.1 : ℝ) - u.2 * ξ) * ((u.1 : ℝ) - u.2 * ξ'))
    (ha : F.1 * (ξ - ξ') = 1) : nLagrangeApproximability n ξ ≤ M := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (not_lt.mpr bot_le)
  | top => exact le_top
  | coe c =>
    have hc' : M < c := EReal.coe_lt_coe_iff.mp hc
    have h1 : Tendsto (fun q : ℚ => (q : ℝ)) (comap ((↑) : ℚ → ℝ) (𝓝[≠] ξ)) (𝓝 ξ) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun q : ℚ => M * |F.1| * |(q : ℝ) - ξ'|) (comap ((↑) : ℚ → ℝ) (𝓝[≠] ξ))
        (𝓝 (M * |F.1| * |ξ - ξ'|)) :=
      ((h1.sub_const ξ').abs).const_mul _
    have hval : M * |F.1| * |ξ - ξ'| = M := by rw [mul_assoc, ← abs_mul, ha, abs_one, mul_one]
    rw [hval] at h2
    have h3 : ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝[≠] ξ), (q : ℝ) ≠ ξ :=
      Filter.eventually_comap.mpr (eventually_mem_nhdsWithin.mono fun y hy q hq => hq ▸ hy)
    unfold nLagrangeApproximability
    refine limsup_le_of_le (h := ?_)
    filter_upwards [h2 (Iio_mem_nhds hc'), h3] with q hq hqξ
    have hq' : M * |F.1| * |(q : ℝ) - ξ'| < c := hq
    refine EReal.coe_le_coe_iff.mpr ?_
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hgood := h.2 (q.num, (q.den : ℤ))
      (fun h0 => q.den_nz (by simpa using congrArg Prod.snd h0))
    rw [hev] at hgood
    have hA : ∀ ζ : ℝ, (((q.num, (q.den : ℤ)) : ℤ × ℤ).1 : ℝ) -
        (((q.num, (q.den : ℤ)) : ℤ × ℤ).2 : ℝ) * ζ = q.den * ((q : ℝ) - ζ) := by
      intro ζ
      simp only [Int.cast_natCast]
      rw [Rat.cast_def]
      field_simp
    rw [hA, hA] at hgood
    have hgcd : Int.gcd (((q.num, (q.den : ℤ)) : ℤ × ℤ).2) n = Nat.gcd q.den n := rfl
    rw [hgcd] at hgood
    have hpos : 0 < (q.den : ℝ) ^ 2 * |(q : ℝ) - ξ| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hqξ)
      positivity
    rw [div_le_iff₀ hpos]
    have e : M * |F.1 * (q.den * ((q : ℝ) - ξ)) * (q.den * ((q : ℝ) - ξ'))| =
        (M * |F.1| * |(q : ℝ) - ξ'|) * ((q.den : ℝ) ^ 2 * |(q : ℝ) - ξ|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hd]
      ring
    rw [e] at hgood
    exact hgood.trans (mul_le_mul_of_nonneg_right hq'.le hpos.le)

/-- The `λ_n` bound in vector form for the degenerate form `t (s - t ξ)`. -/
private lemma lag_vec {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : Irrational ξ) {L : ℝ}
    (hL : nLagrangeApproximability n ξ = L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℤ × ℤ, w.2 ≠ 0 → |(w.1 : ℝ) / w.2 - ξ| < δ →
      (Int.gcd w.2 n : ℝ) ≤ (L + ε) * |ev (0, 1, -ξ) w| := by
  have hlt : nLagrangeApproximability n ξ < ((L + ε : ℝ) : EReal) := by
    rw [hL]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  unfold nLagrangeApproximability at hlt
  have hev := eventually_lt_of_limsup_lt hlt
  rw [Filter.eventually_comap, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  refine ⟨δ, hδ, fun w hw2 hw => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (w.1 : ℚ) / w.2 := ⟨_, rfl⟩
  have hrR : (r : ℝ) = (w.1 : ℝ) / w.2 := by
    rw [hr]
    push_cast
    rfl
  have hrξ : (r : ℝ) ≠ ξ := fun h => hξ ⟨r, h⟩
  have hterm := EReal.coe_lt_coe_iff.mp (hδ' (by rw [Real.dist_eq, hrR]; exact hw) hrξ r rfl)
  have hD : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hE : 0 < |(r : ℝ) - ξ| := abs_pos.mpr (sub_ne_zero.mpr hrξ)
  rw [div_lt_iff₀ (by positivity)] at hterm
  obtain ⟨k, hk⟩ := Rat.den_dvd w.1 w.2
  rw [Rat.divInt_eq_div, ← hr] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hw2 hk
  have hK : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hgcd : (Int.gcd w.2 n : ℝ) ≤ (Nat.gcd r.den n : ℝ) * |(k : ℝ)| := by
    have h1 : Int.gcd w.2 n = Nat.gcd n (r.den * k.natAbs) := by
      rw [hk, Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_comm]
    have h2 : Nat.gcd n (r.den * k.natAbs) ≤ Nat.gcd r.den n * k.natAbs := by
      have hpos : 0 < Nat.gcd n r.den * k.natAbs :=
        Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega)) (Int.natAbs_pos.mpr hk0)
      have hdvd : Nat.gcd n (r.den * k.natAbs) ∣ Nat.gcd n r.den * k.natAbs := by
        rw [← Nat.gcd_mul_right]
        exact Nat.dvd_gcd (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
      rw [Nat.gcd_comm r.den n]
      exact Nat.le_of_dvd hpos hdvd
    rw [h1]
    have : ((Nat.gcd r.den n * k.natAbs : ℕ) : ℝ) = (Nat.gcd r.den n : ℝ) * |(k : ℝ)| := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← this]
    exact_mod_cast h2
  have hevw : ev (0, 1, -ξ) w = (r.den : ℝ) ^ 2 * (k : ℝ) ^ 2 * ((r : ℝ) - ξ) := by
    have hw2R : (w.2 : ℝ) = r.den * k := by exact_mod_cast hk
    have hw2R0 : (w.2 : ℝ) ≠ 0 := by exact_mod_cast hw2
    have e2 : (r.den : ℝ) ^ 2 * (k : ℝ) ^ 2 = (w.2 : ℝ) ^ 2 := by
      rw [hw2R]
      ring
    rw [e2, hrR]
    simp only [ev]
    field_simp
    ring
  rw [hevw, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.den : ℝ) ^ 2),
    abs_pow]
  have hGk : (Nat.gcd r.den n : ℝ) * |(k : ℝ)| ≤ (Nat.gcd r.den n : ℝ) * |(k : ℝ)| ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  calc _ ≤ _ := hgcd
    _ ≤ _ := hGk
    _ ≤ (L + ε) * ((r.den : ℝ) ^ 2 * |(r : ℝ) - ξ|) * |(k : ℝ)| ^ 2 :=
      mul_le_mul_of_nonneg_right hterm.le (by positivity)
    _ = _ := by ring

/-- Every finite value of `λ_n` is an admissible bound for some form of discriminant one. -/
private lemma good_of_lagrange {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ : Irrational ξ) {L : ℝ}
    (hL : nLagrangeApproximability n ξ = L) : ∃ F, Good n L F := by
  obtain ⟨δ1, hδ1, hv1⟩ := lag_vec hn hξ hL one_pos
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ1
  have hstep : ∀ k : ℕ, ∃ p x q y : ℤ, p * y - x * q = 1 ∧ 0 < q ∧
      |(q : ℝ) * ξ - p| ≤ 1 / (k + 1) ∧
      tf (0, 1, -ξ) p x q y ∈ Set.Icc (-(|L| + 2), -(|L| + 2), -(|L| + 2))
        (|L| + 2, |L| + 2, |L| + 2) := by
    intro k
    obtain ⟨p, q, hq, hqN, hco, hpq⟩ := dirichlet_coprime ξ (N := k + N0 + 1) (by omega)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqN' : (q : ℝ) ≤ k + N0 + 1 := by exact_mod_cast hqN
    have hpq' : |(q : ℝ) * ξ - p| * (((k + N0 + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact hpq
    push_cast at hpq'
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hN00 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg N0
    have hevpq : ev (0, 1, -ξ) (p, q) = -(q * ((q : ℝ) * ξ - p)) := by
      simp only [ev]
      ring
    have hup : |ev (0, 1, -ξ) (p, q)| ≤ 1 := by
      rw [hevpq, abs_neg, abs_mul, abs_of_pos hq0]
      nlinarith [abs_nonneg ((q : ℝ) * ξ - p)]
    have hclose : |(p : ℝ) / q - ξ| < δ1 := by
      have e : (p : ℝ) / q - ξ = -(((q : ℝ) * ξ - p) / q) := by
        field_simp
        ring
      rw [e, abs_neg, abs_div, abs_of_pos hq0]
      have h1 : |(q : ℝ) * ξ - p| / q ≤ |(q : ℝ) * ξ - p| :=
        div_le_self (abs_nonneg _) hq1
      have h2 : |(q : ℝ) * ξ - p| ≤ 1 / ((N0 : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [abs_nonneg ((q : ℝ) * ξ - p)]
      linarith
    have hlo := (one_le_gcd hn q).trans (hv1 (p, q) hq.ne' hclose)
    have hne : ev (0, 1, -ξ) (p, q) ≠ 0 := by
      intro h0
      rw [h0] at hlo
      simp at hlo
      linarith
    have hpos : 0 < |ev (0, 1, -ξ) (p, q)| := abs_pos.mpr hne
    obtain ⟨x, y, hdet, hb⟩ := reduce hco hne
    refine ⟨p, x, q, y, hdet, hq, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg ((q : ℝ) * ξ - p)]
    · have hd' : disc (tf (0, 1, -ξ) p x q y) = 1 := by
        rw [disc_tf, hdet]
        simp [disc]
      have hc := abs_c_le hd' hne
      have hb1 : |(tf (0, 1, -ξ) p x q y).2.1| ≤ 1 := hb.trans hup
      have hb2 : (tf (0, 1, -ξ) p x q y).2.1 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (tf (0, 1, -ξ) p x q y).2.1]
      have hc2 : |(tf (0, 1, -ξ) p x q y).2.2| ≤ |L| + 2 := by
        calc _ ≤ ((tf (0, 1, -ξ) p x q y).2.1 ^ 2 + 1) / (4 * |(tf (0, 1, -ξ) p x q y).1|) := hc
          _ ≤ 2 / (4 * |ev (0, 1, -ξ) (p, q)|) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ |L| + 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [le_abs_self L, abs_nonneg L]
      have hL0 : (0 : ℝ) ≤ |L| := abs_nonneg L
      exact mem_box (by change |ev (0, 1, -ξ) (p, q)| ≤ _; linarith) (by linarith) hc2
  choose p x q y hdet hq hpq hbox using hstep
  refine compact_step hn (fun k => tf (0, 1, -ξ) (p k) (x k) (q k) (y k)) p x q y hdet
    (fun k => by rw [disc_tf, hdet]; simp [disc]) hbox ?_
  intro u hu ε hε
  obtain ⟨δ, hδ, hv⟩ := lag_vec hn hξ hL hε
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (|L| + 2) * ((u.1 : ℝ) ^ 2 + |(u.1 : ℝ)| * |(u.2 : ℝ)| +
      (u.2 : ℝ) ^ 2) := ⟨_, rfl⟩
  have hKb : ∀ k, |ev (tf (0, 1, -ξ) (p k) (x k) (q k) (y k)) u| ≤ K := fun k => by
    rw [hK]
    exact abs_ev_le (hbox k) u
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈K / δ⌉₊ := ⟨_, rfl⟩
  obtain ⟨c, hc, hsep⟩ := sep hξ T
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℕ, B0 = u.2.natAbs + ⌈(|(u.2 : ℝ)| + T) / c⌉₊ := ⟨_, rfl⟩
  obtain ⟨c', hc', hsep'⟩ := sep hξ B0
  obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt hc'
  filter_upwards [eventually_ge_atTop k1] with k hk
  have hqk : (0 : ℝ) < q k := by exact_mod_cast hq k
  have hpq1 : |(p k : ℝ) - q k * ξ| ≤ 1 / (k + 1) := by
    rw [abs_sub_comm]
    exact hpq k
  have hqB : (B0 : ℤ) < q k := by
    by_contra hle
    have hle := not_lt.mp hle
    have h1 := hsep' (p k) (q k) (hq k).ne' (by rw [abs_of_pos (hq k)]; exact hle)
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k1 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hk 1
    rw [mul_comm] at h1
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ, w = act (p k) (x k) (q k) (y k) u := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := hw ▸ act_ne_zero (hdet k) hu
  have hu2 : u.2 = p k * w.2 - q k * w.1 := by
    rw [hw]
    simp only [act]
    linear_combination (-u.2) * hdet k
  have hwT : (T : ℤ) < |w.2| := by
    by_contra hle
    have hle := not_lt.mp hle
    by_cases hw2 : w.2 = 0
    · have hw1 : w.1 ≠ 0 := fun h1 => hw0 (Prod.ext h1 hw2)
      have h0 : u.2 = -(q k * w.1) := by
        rw [hu2, hw2]
        ring
      have h1 : q k ≤ |u.2| := by
        rw [h0, abs_neg, abs_mul, abs_of_pos (hq k)]
        exact le_mul_of_one_le_right (hq k).le (Int.one_le_abs hw1)
      have h2 : |u.2| ≤ B0 := by
        rw [hB0, Int.abs_eq_natAbs]
        push_cast
        omega
      omega
    · have hcw := hsep w.1 w.2 hw2 hle
      have hreal : (q k : ℝ) * ((w.1 : ℝ) - ξ * w.2) = w.2 * ((p k : ℝ) - q k * ξ) - u.2 := by
        rw [hu2]
        push_cast
        ring
      have hw2T : |(w.2 : ℝ)| ≤ T := by exact_mod_cast hle
      have hpq2 : |(p k : ℝ) - q k * ξ| ≤ 1 := by
        refine hpq1.trans ?_
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h1 : (q k : ℝ) * |(w.1 : ℝ) - ξ * w.2| ≤ |(u.2 : ℝ)| + T := by
        calc (q k : ℝ) * |(w.1 : ℝ) - ξ * w.2| = |(q k : ℝ) * ((w.1 : ℝ) - ξ * w.2)| := by
              rw [abs_mul, abs_of_pos hqk]
          _ = |(w.2 : ℝ) * ((p k : ℝ) - q k * ξ) - u.2| := by rw [hreal]
          _ ≤ |(w.2 : ℝ) * ((p k : ℝ) - q k * ξ)| + |(u.2 : ℝ)| := abs_sub _ _
          _ ≤ T + |(u.2 : ℝ)| := by
            rw [abs_mul]
            nlinarith [abs_nonneg (w.2 : ℝ), abs_nonneg ((p k : ℝ) - q k * ξ)]
          _ = _ := by ring
      have h2 : (|(u.2 : ℝ)| + T) / c < q k := by
        have h3 := Nat.le_ceil ((|(u.2 : ℝ)| + T) / c)
        have hqB' : ((B0 : ℤ) : ℝ) < q k := by exact_mod_cast hqB
        rw [hB0] at hqB'
        push_cast at hqB'
        linarith [abs_nonneg (u.2 : ℝ)]
      rw [div_lt_iff₀ hc] at h2
      nlinarith
  have hw2ne : w.2 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hwT
    omega
  have hclose : |(w.1 : ℝ) / w.2 - ξ| < δ := by
    have hw2R : (w.2 : ℝ) ≠ 0 := by exact_mod_cast hw2ne
    have hevw : ev (0, 1, -ξ) w = (w.2 : ℝ) ^ 2 * ((w.1 : ℝ) / w.2 - ξ) := by
      simp only [ev]
      field_simp
      ring
    have hb := hKb k
    rw [ev_tf, ← hw, hevw, abs_mul, abs_of_nonneg (sq_nonneg _)] at hb
    have hw2sq : K / δ < (w.2 : ℝ) ^ 2 := by
      have h1 : K / δ ≤ T := hT ▸ Nat.le_ceil _
      have h2 : (T : ℝ) < |(w.2 : ℝ)| := by exact_mod_cast hwT
      have h3 : |(w.2 : ℝ)| ≤ (w.2 : ℝ) ^ 2 := by
        have h4 : (1 : ℝ) ≤ |(w.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hw2ne
        rw [← sq_abs]
        nlinarith
      linarith
    rw [div_lt_iff₀ hδ] at hw2sq
    by_contra hX
    have hX := not_lt.mp hX
    nlinarith [abs_nonneg ((w.1 : ℝ) / w.2 - ξ)]
  have := hv w hw2ne hclose
  rw [hw, ← ev_tf] at this
  exact this

end Helpers

/-- **Common minimum of the $n$-Lagrange and $n$-Markoff spectra.** For every integer $n \ge 1$
there is a real number $\alpha$ that is the least element both of the $n$-Lagrange spectrum $L_n$
and of the $n$-Markoff spectrum $M_n$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 12 (`integers-2025-A47-prop-12`). -/
public theorem exists_isLeast_nLagrangeSpectrum_nMarkoffSpectrum (n : ℕ) (hn : 1 ≤ n) :
    ∃ α : ℝ, IsLeast (nLagrangeSpectrum n) α ∧ IsLeast (nMarkoffSpectrum n) α := by
  have hne : {M : ℝ | ∃ F, Good n M F}.Nonempty := ⟨_, _, golden_good hn⟩
  have hbdd : BddBelow {M : ℝ | ∃ F, Good n M F} := ⟨0, fun M ⟨_, hF⟩ => (good_pos hn hF).le⟩
  obtain ⟨F, hF⟩ := good_inf hn hne
  obtain ⟨ξ, ξ', hξ, hξ', hne', hev, ha⟩ := pair_of_good hn hF
  have hμ := markoff_le hF (good_pos hn hF) hev ha
  have hlam := lagrange_le hF hev ha
  have lowL : ∀ η : ℝ, Irrational η → ∀ L : ℝ, nLagrangeApproximability n η = L →
      sInf {M : ℝ | ∃ F, Good n M F} ≤ L := fun η hη L hL =>
    csInf_le hbdd (good_of_lagrange hn hη hL)
  have lowM : ∀ η η' : ℝ, Irrational η → Irrational η' → η ≠ η' → ∀ M : ℝ,
      nMarkoffApproximability n η η' = M → sInf {M : ℝ | ∃ F, Good n M F} ≤ M :=
    fun η η' hη hη' hne M hM => csInf_le hbdd ⟨_, good_of_markoff hη hη' hne hM.le⟩
  refine ⟨sInf {M : ℝ | ∃ F, Good n M F}, ⟨⟨ξ, hξ, ?_⟩, ?_⟩, ⟨⟨ξ, ξ', hξ, hξ', hne', ?_⟩, ?_⟩⟩
  · have hL := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hlam)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (lagrange_nonneg n ξ))
    rw [← hL] at hlam ⊢
    exact congrArg _ (le_antisymm (EReal.coe_le_coe_iff.mp hlam) (lowL ξ hξ _ hL.symm))
  · rintro α ⟨η, hη, hα⟩
    exact lowL η hη α hα
  · have hM := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hμ)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (markoff_nonneg n ξ ξ'))
    rw [← hM] at hμ ⊢
    exact congrArg _ (le_antisymm (EReal.coe_le_coe_iff.mp hμ) (lowM ξ ξ' hξ hξ' hne' _ hM.symm))
  · rintro α ⟨η, η', hη, hη', hne, hα⟩
    exact lowM η η' hη hη' hne α hα

end

end MetaMathlibExt
