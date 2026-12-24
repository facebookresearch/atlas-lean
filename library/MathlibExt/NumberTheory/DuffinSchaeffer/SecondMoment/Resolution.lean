/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Defs
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Resolution.Valuations
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree

/-!
# Resolution of a minimal counterexample

We prove `noStructuredNearCounterexample`, Proposition 2.2 of M. Hauke-Treuer, S. Vazquez and
A. Walker (*Proving the Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2, Section
5), in the specialisation $f = g = \varphi$, $\varepsilon = 1/4$ of `Defs.lean`.

Let $\mathcal{E}' \subseteq \mathcal{E}$ have properties (2) and (3), with projections $V'$, $W'$.
Choose $w_0 \in W'$ maximising $w^+$ and, for $w \in W'$, $v_0(w)$ among the neighbours of $w$
maximising $v^+$. Property (2) twice gives
$\mu(\mathcal{E}')^2 \le \frac{16}{9}\mu(V')\mu(W')\, T$ with
$T = \sum_{v \sim w_0} \mu_\psi(v)\, \mu_\theta(\Gamma(v))$. The bounds
$\psi(v) \le 1/(v^- w_0^+)$, $\theta(w) \le 1/(v_0(w)^+ w^-)$, the injectivity of
$v \mapsto (v^+, \{p \mid v^-\})$ and the anatomy lemmas give $T \le 4Q e^{-3Ct}$ with
$Q = \exp(24 e^{12})$ (`measE_sq_le`). Property (1) then forces $1000^{4P} < \frac{1024}{9} Q$,
which fails for $p_0$ large.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-- **The side weight.** `sideWeight N v` is $\varphi(v)/(v\, v^-)$, where $v^-$ is
`downPart N v`. -/
noncomputable def sideWeight (N v : ℕ) : ℝ :=
  (Nat.totient v : ℝ) / (v * downPart N v)

/-- **The anatomy constant.** $Q = \exp(24 e^{12})$. -/
noncomputable def rankinConst : ℝ := exp (24 * exp 12)

/-- `sideWeight N v` $\ge 0$. -/
theorem sideWeight_nonneg (N v : ℕ) : 0 ≤ sideWeight N v := by
  unfold sideWeight; positivity

/-- **Injection into a box.** If every $v \in G$ is close to $N$ with $v^+ \le K$, and
$\mathrm{ind}(v)\, \varphi(v)/(v v^-) \le F(v^+, T(v^-))$ with $F \ge 0$, where $T(n)$ is the set of
prime factors of $n$, then $\sum_{v \in G} \mathrm{ind}(v)\, \varphi(v)/(v v^-) \le
\sum_{m \in [1, K]} \sum_{T \subseteq T(N)} F(m, T)$ (the map $v \mapsto (v^+, T(v^-))$ is
injective on $G$). -/
theorem sum_le_sum_box {N : ℕ} (hN : 0 < N) {G : Finset ℕ} (hG : ∀ v ∈ G, NearN N v) {K : ℕ}
    (hK : ∀ v ∈ G, upPart N v ≤ K) (ind : ℕ → ℝ) (F : ℕ → Finset ℕ → ℝ)
    (hF : ∀ m T, 0 ≤ F m T)
    (hb : ∀ v ∈ G, ind v * sideWeight N v ≤ F (upPart N v) (downPart N v).primeFactors) :
    ∑ v ∈ G, ind v * sideWeight N v ≤
      ∑ m ∈ Icc 1 K, ∑ T ∈ N.primeFactors.powerset, F m T := by
  rw [← sum_product']
  set ι : ℕ → ℕ × Finset ℕ := fun v ↦ (upPart N v, (downPart N v).primeFactors) with hι
  have hinj : Set.InjOn ι G := by
    intro v₁ h₁ v₂ h₂ h
    simp only [hι, Prod.mk.injEq] at h
    have hd : downPart N v₁ = downPart N v₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree (squarefree_downPart hN (hG v₁ h₁)), h.2,
        Nat.prod_primeFactors_of_squarefree (squarefree_downPart hN (hG v₂ h₂))]
    have e₁ := mul_downPart N v₁
    have e₂ := mul_downPart N v₂
    rw [hd, h.1] at e₁
    exact Nat.eq_of_mul_eq_mul_right (downPart_pos hN) (e₁.trans e₂.symm)
  calc ∑ v ∈ G, ind v * sideWeight N v ≤ ∑ v ∈ G, F (ι v).1 (ι v).2 := sum_le_sum hb
    _ = ∑ x ∈ G.image ι, F x.1 x.2 := (sum_image (f := fun x ↦ F x.1 x.2) hinj).symm
    _ ≤ ∑ x ∈ Icc 1 K ×ˢ N.primeFactors.powerset, F x.1 x.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hF _ _
        intro x hx
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        simp only [hι, mem_product, mem_Icc, mem_powerset]
        exact ⟨⟨upPart_pos (hG v hv).1, hK v hv⟩,
          Nat.primeFactors_mono (downPart_dvd N v) hN.ne'⟩

/-- A prime factor of $N$ is at least $1$. -/
private theorem one_le_of_mem_primeFactors {N p : ℕ} (hp : p ∈ N.primeFactors) : 1 ≤ p :=
  (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- **Side sum without condition.** $\sum_{v \in G} \varphi(v)/(v\,v^-) \le K$ when every
$v \in G$ is close to $N$ and has $v^+ \le K$. -/
theorem sum_sideWeight_le {N : ℕ} (hN : 0 < N) {G : Finset ℕ} (hG : ∀ v ∈ G, NearN N v)
    {K : ℕ} (hK : ∀ v ∈ G, upPart N v ≤ K) :
    ∑ v ∈ G, sideWeight N v ≤ K := by
  have := sum_le_sum_box hN hG hK (fun _ ↦ 1) (fun _ T ↦ primeWeight N.primeFactors T)
    (fun _ _ ↦ primeWeight_nonneg fun _ ↦ one_le_of_mem_primeFactors)
    (fun v hv ↦ by rw [one_mul]; exact totient_div_le_primeWeight hN (hG v hv))
  simp only [one_mul, sum_primeWeight, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at this
  simpa using this

/-- **Side sum with a condition on $v^-$** (anatomy lemma (A1) with $\lambda = 12t$). If every
$v \in G$ is close to $N$ and has $v^+ \le K$, then for $t \ge 1$ and every real $c$,
$\sum_{v \in G,\ \mathrm{recipSum}(t, T(v^-)) \ge c} \varphi(v)/(v\,v^-) \le K e^{-12tc} Q$,
where $T(n)$ is the set of prime factors of $n$ and $Q = $ `rankinConst`. -/
theorem sum_sideWeight_down_le {N : ℕ} (hN : 0 < N) {G : Finset ℕ} (hG : ∀ v ∈ G, NearN N v)
    {K : ℕ} (hK : ∀ v ∈ G, upPart N v ≤ K) {t : ℝ} (ht : 1 ≤ t) (c : ℝ) :
    ∑ v ∈ G, (if c ≤ recipSum t (downPart N v).primeFactors then (1 : ℝ) else 0) *
        sideWeight N v ≤ K * (exp (-(12 * t * c)) * rankinConst) := by
  have hS : ∀ p ∈ N.primeFactors, 1 ≤ p := fun _ ↦ one_le_of_mem_primeFactors
  refine (sum_le_sum_box hN hG hK _
    (fun _ T ↦ if c ≤ recipSum t T then primeWeight N.primeFactors T else 0)
    (fun _ _ ↦ by split_ifs <;> first | exact le_rfl | exact primeWeight_nonneg hS)
    (fun v hv ↦ by
      split_ifs <;> simp [totient_div_le_primeWeight hN (hG v hv), sideWeight])).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
  refine (sum_primeWeight_le hS (by linarith : (0 : ℝ) ≤ 12 * t) c).trans ?_
  exact mul_le_mul_of_nonneg_left (rankinProd_le ht _) (exp_pos _).le

/-- **Side sum with a condition on $v^+$** (anatomy lemma (A2) with $\lambda = 12t$). If every
$v \in G$ is close to $N$ and has $v^+ \le K$, then for $t \ge 1$ and every real $c$,
$\sum_{v \in G,\ \mathrm{recipSum}(t, T(v^+)) \ge c} \varphi(v)/(v\,v^-) \le K e^{-12tc} Q$,
where $T(n)$ is the set of prime factors of $n$ and $Q = $ `rankinConst`. -/
theorem sum_sideWeight_up_le {N : ℕ} (hN : 0 < N) {G : Finset ℕ} (hG : ∀ v ∈ G, NearN N v)
    {K : ℕ} (hK : ∀ v ∈ G, upPart N v ≤ K) {t : ℝ} (ht : 1 ≤ t) (c : ℝ) :
    ∑ v ∈ G, (if c ≤ recipSum t (upPart N v).primeFactors then (1 : ℝ) else 0) *
        sideWeight N v ≤ K * (exp (-(12 * t * c)) * rankinConst) := by
  have hS : ∀ p ∈ N.primeFactors, 1 ≤ p := fun _ ↦ one_le_of_mem_primeFactors
  refine (sum_le_sum_box hN hG hK _
    (fun m T ↦ if c ≤ recipSum t m.primeFactors then primeWeight N.primeFactors T else 0)
    (fun _ _ ↦ by split_ifs <;> first | exact le_rfl | exact primeWeight_nonneg hS)
    (fun v hv ↦ by
      split_ifs <;> simp [totient_div_le_primeWeight hN (hG v hv), sideWeight])).trans ?_
  have h1 : ∀ m ∈ Icc 1 K, ∑ T ∈ N.primeFactors.powerset,
      (if c ≤ recipSum t m.primeFactors then primeWeight N.primeFactors T else 0) =
      ((if c ≤ recipSum t m.primeFactors then 1 else 0 : ℕ) : ℝ) := fun m _ ↦ by
    split_ifs <;> simp [sum_primeWeight]
  rw [sum_congr rfl h1, ← Nat.cast_sum, ← card_filter]
  refine (card_filter_le (by linarith : (0 : ℝ) ≤ 12 * t) c K).trans ?_
  rw [mul_left_comm (K : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rankinProd_le ht _) (Nat.cast_nonneg K)) (exp_pos _).le

/-- Summing over the first coordinates $v$ of $\mathcal{E}'$ and then over the neighbours
$w$ of $v$ is summing over $\mathcal{E}'$. -/
private theorem sum_pairs_fst (E' : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) :
    ∑ v ∈ E'.image Prod.fst, ∑ w ∈ (E'.filter fun e ↦ e.1 = v).image Prod.snd, f v w =
      ∑ e ∈ E', f e.1 e.2 := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := E'.image Prod.fst)
    (fun e he ↦ mem_image_of_mem _ he)]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_image]
  · refine sum_congr rfl fun e he ↦ ?_
    rw [(mem_filter.1 he).2]
  · intro x hx y hy hxy
    exact Prod.ext ((mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm)
      hxy

/-- Summing over the second coordinates $w$ of $\mathcal{E}'$ and then over the neighbours
$v$ of $w$ is summing over $\mathcal{E}'$. -/
private theorem sum_pairs_snd (E' : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) :
    ∑ w ∈ E'.image Prod.snd, ∑ v ∈ (E'.filter fun e ↦ e.2 = w).image Prod.fst, f v w =
      ∑ e ∈ E', f e.1 e.2 := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := E'.image Prod.snd)
    (fun e he ↦ mem_image_of_mem _ he)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_image]
  · refine sum_congr rfl fun e he ↦ ?_
    rw [(mem_filter.1 he).2]
  · intro x hx y hy hxy
    exact Prod.ext hxy
      ((mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm)

/-- $\mu^{\varphi}_{\psi}(v) \le \varphi(v)/(v d K)$ when $\psi(v) d K \le 1$. -/
theorem phiWeight_le {ψ : ℕ → ℝ} {v d K : ℕ} (hd : 0 < d) (hK : 0 < K) (h : ψ v * (d * K) ≤ 1) :
    phiWeight ψ v ≤ (Nat.totient v : ℝ) / (v * d) / K := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp [phiWeight]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have e : phiWeight ψ v = (Nat.totient v : ℝ) / (v * d) / K * (ψ v * (d * K)) := by
    unfold phiWeight; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by positivity) h

/-- The final comparison: if $e > 0$, $B \ge 0$, $0 \le XY$, $\mu \le XY$,
$\frac12 B^P (XYe)^{3/4} < \mu$ and $\mu^2 \le M\,XY e^3$, then $B^{4P} < 16M$. -/
private theorem pow_lt_of_bounds {μ X Y e M B : ℝ} {P : ℕ} (he : 0 < e) (hB : 0 ≤ B)
    (hXY : 0 ≤ X * Y) (hμ : μ ≤ X * Y)
    (h1 : 1 / 2 * B ^ P * (X * Y * e) ^ (3 / 4 : ℝ) < μ) (hsq : μ ^ 2 ≤ M * (X * Y) * e ^ 3) :
    B ^ (4 * P) < 16 * M := by
  set b := B ^ P with hb
  have hb0 : 0 ≤ b := pow_nonneg hB P
  have hZ : 0 ≤ X * Y * e := mul_nonneg hXY he.le
  set s := (X * Y * e) ^ (1 / 4 : ℝ) with hs
  have hs3 : (X * Y * e) ^ (3 / 4 : ℝ) = s ^ 3 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hZ]; norm_num
  have hs4 : X * Y * e = s ^ 4 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hZ]; norm_num
  rw [hs3] at h1
  have hs0 : 0 ≤ s := Real.rpow_nonneg hZ _
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : X * Y * e = 0 := by rw [hs4, ← h]; norm_num
      have : X * Y = 0 := by
        rcases mul_eq_zero.1 this with h' | h'
        · exact h'
        · exact absurd h' he.ne'
      linarith
  -- from `μ ≤ X Y = s^4 / e`
  have hμe : μ * e ≤ s ^ 4 := by rw [← hs4]; nlinarith
  have hbe : b * e < 2 * s := by
    have : 1 / 2 * b * s ^ 3 * e < s ^ 4 := by nlinarith
    have h3 : 0 < s ^ 3 := by positivity
    nlinarith
  have hsq' : μ ^ 2 * e ≤ M * s ^ 4 * e ^ 3 := by
    rw [← hs4]; nlinarith
  have hb2 : b ^ 2 * s ^ 2 < 4 * M * e ^ 2 := by
    have h4 : (1 / 2 * b * s ^ 3) ^ 2 < μ ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    have h5 : (1 / 2 * b * s ^ 3) ^ 2 * e < M * s ^ 4 * e ^ 3 :=
      (mul_lt_mul_of_pos_right h4 he).trans_le hsq'
    have h6 : 0 < s ^ 4 * e := by positivity
    have e1 : b ^ 2 * s ^ 2 * (s ^ 4 * e) = 4 * ((1 / 2 * b * s ^ 3) ^ 2 * e) := by ring
    have e2 : 4 * M * e ^ 2 * (s ^ 4 * e) = 4 * (M * s ^ 4 * e ^ 3) := by ring
    have h7 : b ^ 2 * s ^ 2 * (s ^ 4 * e) < 4 * M * e ^ 2 * (s ^ 4 * e) := by
      rw [e1, e2]; linarith
    exact lt_of_mul_lt_mul_right h7 h6.le
  have hbe2 : b ^ 2 * e ^ 2 ≤ 4 * s ^ 2 := by
    have : 0 ≤ b * e := by positivity
    nlinarith
  have : b ^ 4 * e ^ 2 < 16 * M * e ^ 2 := by
    have : b ^ 4 * e ^ 2 ≤ 4 * (b ^ 2 * s ^ 2) := by nlinarith [sq_nonneg b]
    nlinarith
  have he2 : 0 < e ^ 2 := by positivity
  rw [mul_comm 4 P, pow_mul]
  exact lt_of_mul_lt_mul_right this he2.le

/-- For $\psi, \theta \ge 0$, $\mu(\mathcal{E}') \le \mu(V')\mu(W')$, where $V'$, $W'$ are the
projections of $\mathcal{E}'$. -/
theorem measE_le_mul {ψ θ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (hθ : ∀ n, 0 ≤ θ n)
    (E' : Finset (ℕ × ℕ)) :
    measE ψ θ E' ≤ measV ψ (E'.image Prod.fst) * measV θ (E'.image Prod.snd) :=
  measE_le_mul_of_subset hψ hθ fun _ he ↦
    mem_product.2 ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩

/-- **The key estimate.** For an admissible instance and $\mathcal{E}' \subseteq \mathcal{E}$
with properties (2) and (3) of Proposition 2.1,
$\mu(\mathcal{E}')^2 \le \frac{64}{9} Q\, \mu(V')\mu(W')\, e^{-3Ct}$ with $Q = $ `rankinConst`. -/
theorem measE_sq_le {ψ θ : ℕ → ℝ} {V W : Finset ℕ} {t C : ℝ} {E E' : Finset (ℕ × ℕ)}
    (hA : Admissible ψ θ V W t C E) (hE' : E' ⊆ E) (h2 : IsCombinatoriallyStructured ψ θ E')
    {N : ℕ} (hN : 0 < N)
    (h3 : ∀ e ∈ E', ∀ p : ℕ, p.Prime →
      |(e.1.factorization p : ℤ) - N.factorization p| +
        |(e.2.factorization p : ℤ) - N.factorization p| ≤ 1)
    (hne : E'.Nonempty) :
    measE ψ θ E' ^ 2 ≤ 64 / 9 * rankinConst *
      (measV ψ (E'.image Prod.fst) * measV θ (E'.image Prod.snd)) * exp (-(C * t)) ^ 3 := by
  set V' := E'.image Prod.fst with hV'
  set W' := E'.image Prod.snd with hW'
  set X := measV ψ V'
  set Y := measV θ W'
  set μ := measE ψ θ E'
  set Γ : ℕ → Finset ℕ := fun w ↦ (E'.filter fun e ↦ e.2 = w).image Prod.fst with hΓ
  set Γ' : ℕ → Finset ℕ := fun v ↦ (E'.filter fun e ↦ e.1 = v).image Prod.snd with hΓ'
  have hψ := hA.ψ_nonneg
  have hθ := hA.θ_nonneg
  have ht := hA.one_le_t
  -- basic facts on the pairs
  have hpos : ∀ e ∈ E', 0 < e.1 ∧ 0 < e.2 := fun e he ↦ by
    have h := mem_product.1 (hA.subset (hE' he))
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hA.zero_notMem_V (h0 ▸ h.1),
      Nat.pos_of_ne_zero fun h0 ↦ hA.zero_notMem_W (h0 ▸ h.2)⟩
  have hgcd : ∀ e ∈ E', Nat.gcd e.1 e.2 * N = Nat.gcd e.1 N * Nat.gcd e.2 N := fun e he ↦
    gcd_mul_eq hN (hpos e he).1 (hpos e he).2 (h3 e he)
  have hnear1 : ∀ e ∈ E', NearN N e.1 := fun e he ↦ ⟨(hpos e he).1, fun p hp ↦ by
    have := h3 e he p hp
    have := abs_nonneg ((e.2.factorization p : ℤ) - N.factorization p)
    linarith⟩
  have hnear2 : ∀ e ∈ E', NearN N e.2 := fun e he ↦ ⟨(hpos e he).2, fun p hp ↦ by
    have := h3 e he p hp
    have := abs_nonneg ((e.1.factorization p : ℤ) - N.factorization p)
    linarith⟩
  have hnearV : ∀ v ∈ V', NearN N v := fun v hv ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv; exact hnear1 e he
  have hnearW : ∀ w ∈ W', NearN N w := fun w hw ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hw; exact hnear2 e he
  have hmemΓ : ∀ w, ∀ v ∈ Γ w, ∃ e ∈ E', e.1 = v ∧ e.2 = w := fun w v hv ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact ⟨e, (mem_filter.1 he).1, rfl, (mem_filter.1 he).2⟩
  have hmemΓ' : ∀ v, ∀ w ∈ Γ' v, ∃ e ∈ E', e.1 = v ∧ e.2 = w := fun v w hw ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hw
    exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2, rfl⟩
  have hΓV : ∀ w, Γ w ⊆ V' := fun w v hv ↦ by
    obtain ⟨e, he, rfl, -⟩ := hmemΓ w v hv; exact mem_image_of_mem _ he
  -- the bounds `ψ(v) v⁻ w⁺ ≤ 1` and `θ(w) v⁺ w⁻ ≤ 1`
  have hdg : ∀ e ∈ E', (e.2 : ℝ) * ψ e.1 ≤ Nat.gcd e.1 e.2 ∧
      (e.1 : ℝ) * θ e.2 ≤ Nat.gcd e.1 e.2 := fun e he ↦ by
    have h := hA.dGcd_le e (hE' he)
    have hg : (0 : ℝ) < Nat.gcd e.1 e.2 := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (hpos e he).1
    unfold dGcd at h
    rw [div_le_one hg] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hψb : ∀ e ∈ E', ψ e.1 * (downPart N e.1 * upPart N e.2 : ℕ) ≤ 1 := fun e he ↦ by
    have hg : (0 : ℝ) < Nat.gcd e.1 e.2 := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (hpos e he).1
    have hw := eq_gcd_mul_downPart_mul_upPart (hpos e he).1 (hpos e he).2 (hgcd e he)
    have hw' : (e.2 : ℝ) = Nat.gcd e.1 e.2 * downPart N e.1 * upPart N e.2 := by
      exact_mod_cast hw
    have h := (hdg e he).1
    rw [hw'] at h
    push_cast
    refine le_of_mul_le_mul_left ?_ hg
    nlinarith
  have hθb : ∀ e ∈ E', θ e.2 * (upPart N e.1 * downPart N e.2 : ℕ) ≤ 1 := fun e he ↦ by
    have hg : (0 : ℝ) < Nat.gcd e.1 e.2 := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ (hpos e he).1
    have hv := eq_gcd_mul_downPart_mul_upPart (N := N) (hpos e he).2 (hpos e he).1
      (by rw [Nat.gcd_comm e.2 e.1, hgcd e he, mul_comm])
    rw [Nat.gcd_comm] at hv
    have hv' : (e.1 : ℝ) = Nat.gcd e.1 e.2 * downPart N e.2 * upPart N e.1 := by
      exact_mod_cast hv
    have h := (hdg e he).2
    rw [hv'] at h
    push_cast
    refine le_of_mul_le_mul_left ?_ hg
    nlinarith
  -- the maximal `w⁺` and, for each `w`, the maximal `v⁺`
  obtain ⟨w₀, hw₀, hw₀max⟩ := exists_max_image W' (upPart N) (hne.image _)
  set Kw := upPart N w₀ with hKw
  set Kv : ℕ → ℕ := fun w ↦ (Γ w).sup (upPart N) with hKv
  have hKwpos : 0 < Kw := upPart_pos (hnearW w₀ hw₀).1
  have hle_Kv : ∀ w, ∀ v ∈ Γ w, upPart N v ≤ Kv w := fun w v hv ↦ le_sup (f := upPart N) hv
  have hΓne : ∀ w ∈ W', (Γ w).Nonempty := fun w hw ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hw
    exact ⟨e.1, mem_image.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, rfl⟩⟩
  have hKv_eq : ∀ w ∈ W', ∃ v ∈ Γ w, Kv w = upPart N v := fun w hw ↦
    exists_mem_eq_sup _ (hΓne w hw) _
  have hKvpos : ∀ w ∈ W', 0 < Kv w := fun w hw ↦ by
    obtain ⟨v, hv, h⟩ := hKv_eq w hw
    rw [h]; exact upPart_pos (hnearV v (hΓV w hv)).1
  -- weight bounds
  have hwtθ : ∀ w ∈ W', phiWeight θ w ≤ sideWeight N w / Kv w := fun w hw ↦ by
    obtain ⟨v, hv, h⟩ := hKv_eq w hw
    obtain ⟨e, he, rfl, rfl⟩ := hmemΓ w v hv
    refine phiWeight_le (downPart_pos hN) (hKvpos _ hw) ?_
    have := hθb e he
    rw [h]; push_cast at this ⊢; linarith
  have hwtψ : ∀ v ∈ Γ w₀, phiWeight ψ v ≤ sideWeight N v / Kw := fun v hv ↦ by
    obtain ⟨e, he, rfl, he2⟩ := hmemΓ w₀ v hv
    refine phiWeight_le (downPart_pos hN) hKwpos ?_
    have := hψb e he
    rw [he2] at this; push_cast at this ⊢; exact this
  -- step (a): `(3/4 μ)^2 ≤ T X Y`
  set T := ∑ v ∈ Γ w₀, phiWeight ψ v * measV θ (Γ' v) with hT
  have hμ0 : 0 ≤ μ :=
    sum_nonneg fun e _ ↦ mul_nonneg (phiWeight_nonneg hψ _) (phiWeight_nonneg hθ _)
  have hX0 : 0 ≤ X := measV_nonneg hψ _
  have hY0 : 0 ≤ Y := measV_nonneg hθ _
  have hstepa : (3 / 4 * μ) ^ 2 ≤ T * X * Y := by
    have hA1 : 3 / 4 * μ ≤ measV ψ (Γ w₀) * Y := h2.2 w₀ hw₀
    have hA2 : 3 / 4 * μ * measV ψ (Γ w₀) ≤ T * X := by
      unfold measV
      rw [mul_sum, hT, sum_mul]
      refine sum_le_sum fun v hv ↦ ?_
      have := h2.1 v (hΓV w₀ hv)
      have := phiWeight_nonneg hψ v
      nlinarith
    have : 0 ≤ 3 / 4 * μ := by positivity
    calc (3 / 4 * μ) ^ 2 = 3 / 4 * μ * (3 / 4 * μ) := by ring
      _ ≤ 3 / 4 * μ * (measV ψ (Γ w₀) * Y) := mul_le_mul_of_nonneg_left hA1 this
      _ = 3 / 4 * μ * measV ψ (Γ w₀) * Y := by ring
      _ ≤ T * X * Y := mul_le_mul_of_nonneg_right hA2 hY0
  -- step (b): `T ≤ 4 Q e^{-3Ct}`
  set f : ℕ → ℕ → ℝ := fun v w ↦ sideWeight N v / Kw * (sideWeight N w / Kv w) with hf
  have hf0 : ∀ v w, 0 ≤ f v w := fun v w ↦ by
    simp only [hf]
    exact mul_nonneg (div_nonneg (sideWeight_nonneg _ _) (Nat.cast_nonneg _))
      (div_nonneg (sideWeight_nonneg _ _) (Nat.cast_nonneg _))
  have hT1 : T ≤ ∑ e ∈ E', f e.1 e.2 := by
    rw [← sum_pairs_fst E' f]
    calc T = ∑ v ∈ Γ w₀, ∑ w ∈ Γ' v, phiWeight ψ v * phiWeight θ w := by
          rw [hT]; refine sum_congr rfl fun v _ ↦ ?_; unfold measV; rw [mul_sum]
      _ ≤ ∑ v ∈ Γ w₀, ∑ w ∈ Γ' v, f v w := by
          refine sum_le_sum fun v hv ↦ sum_le_sum fun w hw ↦ ?_
          obtain ⟨e, he, rfl, rfl⟩ := hmemΓ' v w hw
          exact mul_le_mul (hwtψ _ hv) (hwtθ _ (mem_image_of_mem _ he)) (phiWeight_nonneg hθ _)
            (div_nonneg (sideWeight_nonneg _ _) (Nat.cast_nonneg _))
      _ ≤ ∑ v ∈ V', ∑ w ∈ Γ' v, f v w :=
          sum_le_sum_of_subset_of_nonneg (hΓV w₀) fun v _ _ ↦
            sum_nonneg fun w _ ↦ hf0 v w
  -- the two kinds of side sums
  have hsumW : ∑ w ∈ W', sideWeight N w ≤ Kw :=
    sum_sideWeight_le hN hnearW fun w hw ↦ hw₀max w hw
  have hKw' : (0 : ℝ) < Kw := by exact_mod_cast hKwpos
  have hvside : ∀ (ind : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ w ∈ W', ∑ v ∈ Γ w, ind v * sideWeight N v ≤ Kv w * B) →
      ∑ e ∈ E', ind e.1 * f e.1 e.2 ≤ B := fun ind B hB hind ↦ by
    rw [← sum_pairs_snd E' fun v w ↦ ind v * f v w]
    calc ∑ w ∈ W', ∑ v ∈ Γ w, ind v * f v w
        = ∑ w ∈ W', sideWeight N w / (Kw * Kv w) * ∑ v ∈ Γ w, ind v * sideWeight N v := by
          refine sum_congr rfl fun w _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ ↦ ?_
          simp only [hf]; ring
      _ ≤ ∑ w ∈ W', sideWeight N w / (Kw * Kv w) * (Kv w * B) :=
          sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left (hind w hw)
            (div_nonneg (sideWeight_nonneg _ _) (by positivity))
      _ = ∑ w ∈ W', sideWeight N w * (B / Kw) := by
          refine sum_congr rfl fun w hw ↦ ?_
          have : (0 : ℝ) < Kv w := by exact_mod_cast hKvpos w hw
          field_simp
      _ = (∑ w ∈ W', sideWeight N w) * (B / Kw) := by rw [sum_mul]
      _ ≤ Kw * (B / Kw) := mul_le_mul_of_nonneg_right hsumW (by positivity)
      _ = B := by field_simp
  have hwside : ∀ (ind : ℕ → ℝ) (B : ℝ), (∀ w, 0 ≤ ind w) →
      ∑ w ∈ W', ind w * sideWeight N w ≤ Kw * B →
      ∑ e ∈ E', ind e.2 * f e.1 e.2 ≤ B := fun ind B hind0 hind ↦ by
    rw [← sum_pairs_snd E' fun v w ↦ ind w * f v w]
    calc ∑ w ∈ W', ∑ v ∈ Γ w, ind w * f v w
        = ∑ w ∈ W', ind w * sideWeight N w / (Kw * Kv w) * ∑ v ∈ Γ w, sideWeight N v := by
          refine sum_congr rfl fun w _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ ↦ ?_
          simp only [hf]; ring
      _ ≤ ∑ w ∈ W', ind w * sideWeight N w / (Kw * Kv w) * Kv w := by
          refine sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (hind0 w) (sideWeight_nonneg _ _)) (by positivity))
          exact sum_sideWeight_le hN (fun v hv ↦ hnearV v (hΓV w hv)) (hle_Kv w)
      _ = (∑ w ∈ W', ind w * sideWeight N w) / Kw := by
          rw [sum_div]
          refine sum_congr rfl fun w hw ↦ ?_
          have : (0 : ℝ) < Kv w := by exact_mod_cast hKvpos w hw
          field_simp
      _ ≤ B := by rw [div_le_iff₀ hKw']; linarith
  -- splitting according to which part carries the prime sum
  set c := C / 4 with hc
  set B := exp (-(12 * t * c)) * rankinConst with hB
  have hB0 : 0 ≤ B := mul_nonneg (exp_pos _).le (exp_pos _).le
  set iu : ℕ → ℝ := fun n ↦ if c ≤ recipSum t (upPart N n).primeFactors then 1 else 0 with hiu
  set id : ℕ → ℝ := fun n ↦ if c ≤ recipSum t (downPart N n).primeFactors then 1 else 0
    with hid
  have hiu0 : ∀ n, 0 ≤ iu n := fun n ↦ by simp only [hiu]; split_ifs <;> norm_num
  have hid0 : ∀ n, 0 ≤ id n := fun n ↦ by simp only [hid]; split_ifs <;> norm_num
  have hsplit : ∀ e ∈ E', f e.1 e.2 ≤ iu e.1 * f e.1 e.2 + id e.1 * f e.1 e.2 +
      iu e.2 * f e.1 e.2 + id e.2 * f e.1 e.2 := fun e he ↦ by
    have hL := primeSumL_le hN (hpos e he).1 (hpos e he).2 (hgcd e he) t
    have hC := hA.le_primeSumL e (hE' he)
    have h1 : 1 ≤ iu e.1 + id e.1 + iu e.2 + id e.2 := by
      simp only [hiu, hid]
      split_ifs <;> linarith
    have := hf0 e.1 e.2
    nlinarith
  have hS1 := hvside iu B hB0 fun w hw ↦
    sum_sideWeight_up_le hN (fun v hv ↦ hnearV v (hΓV w hv)) (hle_Kv w) ht c
  have hS2 := hvside id B hB0 fun w hw ↦
    sum_sideWeight_down_le hN (fun v hv ↦ hnearV v (hΓV w hv)) (hle_Kv w) ht c
  have hS3 := hwside iu B hiu0
    (sum_sideWeight_up_le hN hnearW (fun w hw ↦ hw₀max w hw) ht c)
  have hS4 := hwside id B hid0
    (sum_sideWeight_down_le hN hnearW (fun w hw ↦ hw₀max w hw) ht c)
  have hTb : T ≤ 4 * B := by
    refine hT1.trans ((sum_le_sum hsplit).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    linarith
  have hBe : B = rankinConst * exp (-(C * t)) ^ 3 := by
    rw [hB, ← exp_nat_mul, mul_comm]
    congr 2
    rw [hc]; push_cast; ring
  -- conclusion
  have hXY : 0 ≤ X * Y := mul_nonneg hX0 hY0
  have : (3 / 4 * μ) ^ 2 ≤ 4 * B * (X * Y) := by
    calc (3 / 4 * μ) ^ 2 ≤ T * X * Y := hstepa
      _ = T * (X * Y) := by ring
      _ ≤ 4 * B * (X * Y) := mul_le_mul_of_nonneg_right hTb hXY
  rw [hBe] at this
  nlinarith

/-- **Proposition 2.2** (Hauke-Treuer–Vazquez–Walker, arXiv:2404.15123v2, Proposition 2.2, with
$f = g = \varphi$ and $\varepsilon = 1/4$). For all large $p_0$, for an admissible instance, no
$\mathcal{E}' \subseteq \mathcal{E}$ with properties (2) and (3) of Proposition 2.1 has
property (1) with $B = 1000$. -/
theorem noStructuredNearCounterexample : NoStructuredNearCounterexample := by
  obtain ⟨p1, hp1⟩ :=
    pow_unbounded_of_one_lt (16 * (64 / 9 * rankinConst)) (by norm_num : (1 : ℝ) < 1000)
  refine ⟨p1, fun p0 hp0 ψ θ V W t C E hA E' hE' h2 h3 h1 ↦ ?_⟩
  obtain ⟨N, hN, hN3⟩ := h3
  have hψ := hA.ψ_nonneg
  have hθ := hA.θ_nonneg
  have hX0 := measV_nonneg hψ (E'.image Prod.fst)
  have hY0 := measV_nonneg hθ (E'.image Prod.snd)
  have hXY := mul_nonneg hX0 hY0
  have hμpos : 0 < measE ψ θ E' := lt_of_le_of_lt (by positivity) h1
  have hne : E'.Nonempty := nonempty_of_sum_ne_zero hμpos.ne'
  have hsq := measE_sq_le hA hE' h2 hN hN3 hne
  have hlt := pow_lt_of_bounds (exp_pos (-(C * t))) (by norm_num : (0 : ℝ) ≤ 1000) hXY
    (measE_le_mul hψ hθ E') h1 hsq
  have hP : p1 ≤ 4 * boundExponent p0 V W := by unfold boundExponent; omega
  have : (1000 : ℝ) ^ p1 ≤ 1000 ^ (4 * boundExponent p0 V W) :=
    pow_le_pow_right₀ (by norm_num) hP
  linarith

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
