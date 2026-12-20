/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Transfer entropy

For processes `(I_n)` and `(J_n)` with values in finite types and a history length (Markov order)
`k`, write `i^{(k)}_n = (i_n, …, i_{n-k+1})`, as the function `Fin k → α` with `m ↦ i_{n-m}`, and
`j^{(k)}_n` likewise. The transfer entropy from `J` to `I` is a function of the joint law `p` of
`(i_{n+1}, i^{(k)}_n, j^{(k)}_n)`, the same at every time `n` for jointly stationary processes:
`TE_{J→I}(p) = ∑ p(a, x, y) log₂ (p(a | x, y) / p(a | x))`. It is the mean Kullback–Leibler
divergence of `p(· | x)` from `p(· | x, y)` and the conditional mutual information
`I(I_{n+1}; J^{(k)}_n | I^{(k)}_n)`; it is nonnegative, and zero exactly when `i_{n+1}` and
`j^{(k)}_n` are conditionally independent given `i^{(k)}_n`. For two binary processes it can be
one bit in one direction and zero in the other while the processes are uncorrelated at the two
times involved and the past of `J` does not improve the best affine prediction of `I`.

## Main definitions

* `InformationTheory.transferEntropy`: the transfer entropy, in bits.

## Main results

* `InformationTheory.transferEntropy_eq_cmi`:
  **Transfer entropy is a conditional mutual information**.
* `InformationTheory.exists_transferEntropy_directed_nonlinear`:
  **Transfer entropy is directed and detects non-linear coupling**.

## Implementation notes

The logarithm is in base two, as in `finiteConditionalMutualInformation`; the sources leave its
base open. A history is a function `Fin k → α`, and the definition takes any `k`.

## References

* T. Schreiber, "Measuring information transfer", Phys. Rev. Lett. 85 (2000) 461–464, in the
  numbering of arXiv:nlin/0001042v1 (the version read): Eqs. (1) and (4).
* O. Stetter, D. Battaglia, J. Soriano and T. Geisel, "Model-free reconstruction of excitatory
  neuronal connectivity from calcium imaging signals", PLoS Comput. Biol. 8 (2012) e1002653:
  Materials and Methods, "Generalized Transfer Entropy", Eq. (9).
-/

@[expose] public section

namespace InformationTheory

open Real
open scoped ENNReal NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A pushforward along an injective map, at an image point. -/
private theorem map_apply_of_injective {δ ε : Type*} (r : PMF δ) {g : δ → ε}
    (hg : Function.Injective g) (z : δ) : (r.map g) (g z) = r z := by
  rw [PMF.map_apply, tsum_eq_single z fun a ha ↦ by simp [(hg.ne ha).symm]]
  simp

/-- **Transfer entropy of a finite joint law.** Let $I$ and $J$ take values in finite sets
$A$ and $B$. For a history length $k\ge 0$, let $p$ be any probability mass function on
$A\times A^k\times B^k$. Write $a$ for the next target value and $x,y$ for the target and source
histories, respectively, listed newest first. Use $p(x,y)$, $p(a,x)$ and $p(x)$ for the marginals.
Put $r(a\mid x,y)=p(a,x,y)/p(x,y)$ and $s(a\mid x)=p(a,x)/p(x)$, taking division by zero as zero.
The transfer entropy from $J$ to $I$, in bits, is

$$T_{J\to I}(p)=\sum_{a,x,y}p(a,x,y)\log_2\!\frac{r(a\mid x,y)}{s(a\mid x)}.$$

An atom with zero joint mass contributes zero. No stationarity assumption is made on $p$.

Source: T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464;
Eq. (4) of arXiv:nlin/0001042v1 uses a stationary Markov approximation and permits different
history lengths. Here both lengths are $k$.

Source: O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012),
e1002653, Methods, “Generalized Transfer Entropy”, Eq. (9), for equal Markov orders. -/
noncomputable def transferEntropy {k : ℕ} (p : PMF (α × (Fin k → α) × (Fin k → β))) : ℝ :=
  ∑ t, (p t).toReal * logb 2 ((p t).toReal / ((p.map fun s ↦ s.2) t.2).toReal /
    (((p.map fun s ↦ (s.1, s.2.1)) (t.1, t.2.1)).toReal / ((p.map fun s ↦ s.2.1) t.2.1).toReal))

/-- **Transfer entropy is conditional mutual information.** Let $U$ be the next target value,
$X$ the target history and $Y$ the source history. Let $p$ be any joint law of $(U,X,Y)$ on
$A\times A^k\times B^k$, for finite $A,B$ and a history length $k\ge 0$.
Write $T$ for its transfer entropy in bits, $r=p(\cdot\mid x,y)$ and $s=p(\cdot\mid x)$.

1. $T=\sum_{x,y}p(x,y)\sum_a r(a)\log_2(r(a)/s(a))$: the two-history law is the first
   argument of the divergence, the target-history law the second. Zero-weight terms contribute zero.
2. $T=I(U;Y\mid X)$, computed by `finiteConditionalMutualInformation` on the law of $(U,Y,X)$.
3. $T\ge 0$.
4. $T=0$ exactly when $p(a,x,y)p(x)=p(a,x)p(x,y)$ for every $a,x,y$; equivalently,
   $U$ and $Y$ are conditionally independent given $X$.

The second identity is proved here; the last two claims then follow from the corresponding
results for finite conditional mutual information.

Source: T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464;
Eqs. (1) and (4) of arXiv:nlin/0001042v1 give the conditional divergence in item 1.

Source: O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012),
e1002653, Methods, text after Eq. (9), for the transition-law comparison and its zero criterion. -/
theorem transferEntropy_eq_cmi {k : ℕ} (p : PMF (α × (Fin k → α) × (Fin k → β))) :
    transferEntropy p = ∑ x, ∑ y, ((p.map fun t ↦ t.2) (x, y)).toReal *
      ∑ a, (p (a, x, y)).toReal / ((p.map fun t ↦ t.2) (x, y)).toReal *
        logb 2 ((p (a, x, y)).toReal / ((p.map fun t ↦ t.2) (x, y)).toReal /
          (((p.map fun t ↦ (t.1, t.2.1)) (a, x)).toReal / ((p.map fun t ↦ t.2.1) x).toReal)) ∧
    transferEntropy p = finiteConditionalMutualInformation (p.map fun t ↦ (t.1, t.2.2, t.2.1)) ∧
    0 ≤ transferEntropy p ∧
    (transferEntropy p = 0 ↔ ∀ a x y, p (a, x, y) * (p.map fun t ↦ t.2.1) x =
      (p.map fun t ↦ (t.1, t.2.1)) (a, x) * (p.map fun t ↦ t.2) (x, y)) := by
  set q := p.map fun t ↦ (t.1, t.2.2, t.2.1)
  have hσ : Function.Injective fun t : α × (Fin k → α) × (Fin k → β) ↦ (t.1, t.2.2, t.2.1) := by
    rintro ⟨a, x, y⟩ ⟨a', x', y'⟩ h
    simp_all [Prod.ext_iff]
  have hq : ∀ a x y, q (a, y, x) = p (a, x, y) := fun a x y ↦ map_apply_of_injective p hσ (a, x, y)
  have hZ : (q.map fun t ↦ t.2.2) = p.map fun t ↦ t.2.1 := by rw [PMF.map_comp]; rfl
  have hXZ : (q.map fun t ↦ (t.1, t.2.2)) = p.map fun t ↦ (t.1, t.2.1) := by rw [PMF.map_comp]; rfl
  have hYZ : ∀ x y, (q.map fun t ↦ t.2) (y, x) = (p.map fun t ↦ t.2) (x, y) := fun x y ↦ by
    rw [PMF.map_comp, show ((fun t ↦ t.2) ∘ fun t : α × (Fin k → α) × (Fin k → β) ↦
      (t.1, t.2.2, t.2.1)) = Prod.swap ∘ fun t ↦ t.2 from rfl, ← PMF.map_comp]
    exact map_apply_of_injective _ Prod.swap_injective (x, y)
  have hcmi : transferEntropy p = finiteConditionalMutualInformation q := by
    rw [finiteConditionalMutualInformation, transferEntropy, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [hq, hZ, hXZ, hYZ]
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  refine ⟨?_, hcmi, hcmi ▸ finiteConditionalMutualInformation_nonneg q, ?_⟩
  · rw [transferEntropy, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    by_cases h0 : ((p.map fun t ↦ t.2) (x, y)).toReal = 0
    · have hle := toReal_le_map_apply p (fun t ↦ t.2) (a, x, y)
      have : (p (a, x, y)).toReal = 0 := le_antisymm (h0 ▸ hle) ENNReal.toReal_nonneg
      simp [this]
    · rw [← mul_assoc, mul_div_cancel₀ _ h0]
  · rw [hcmi, finiteConditionalMutualInformation_eq_zero_iff, forall_congr' fun a ↦ forall_comm]
    refine forall_congr' fun a ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
    rw [hq, hZ, hXZ, hYZ]

/-! ### An example: directed and non-linear coupling of two binary processes -/

/-- Three fair bits. -/
private noncomputable def bits : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype (fun _ ↦ ((1 / 8 : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
    rw [show (8 : ℝ≥0∞) = 8 by rfl, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- The window of the example: three fair bits `(b₀, b₁, b₂)` give `i_n = b₀`, `j_n = b₀ xor b₁`,
`i_{n+1} = b₁` and `j_{n+1} = b₁ xor b₂`. -/
private noncomputable def xorWindow : PMF (Fin 2 → Bool × Bool) :=
  bits.map fun b ↦ ![(b.1, xor b.1 b.2.1), (b.2.1, xor b.2.1 b.2.2)]

/-- Masses of an image of three fair bits. -/
private theorem toReal_map_bits {δ : Type*} [DecidableEq δ] (f : Bool × Bool × Bool → δ) (d : δ) :
    ((bits.map f) d).toReal = ∑ b, if f b = d then (1 / 8 : ℝ) else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun b _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : f b = d
  · simp [h, bits]
  · simp [h, Ne.symm h]

/-- Means under `xorWindow`, as averages over three fair bits. -/
private theorem sum_xorWindow (φ : (Fin 2 → Bool × Bool) → ℝ) :
    ∑ x, (xorWindow x).toReal * φ x =
      ∑ b : Bool × Bool × Bool,
        (1 / 8 : ℝ) * φ ![(b.1, xor b.1 b.2.1), (b.2.1, xor b.2.1 b.2.2)] := by
  rw [xorWindow, ← sum_toReal_mul_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [bits]

private theorem negMulLog_half : negMulLog (1 / 2) = log 2 / 2 := by
  rw [negMulLog, one_div, log_inv]
  ring

private theorem negMulLog_quarter : negMulLog (1 / 4) = log 2 / 2 := by
  rw [negMulLog, show (4 : ℝ) = 2 ^ 2 by norm_num, one_div, log_inv, log_pow]
  ring

private theorem negMulLog_eighth : negMulLog (1 / 8) = 3 * log 2 / 8 := by
  rw [negMulLog, show (8 : ℝ) = 2 ^ 3 by norm_num, one_div, log_inv, log_pow]
  ring

/-! Constant histories of length one carry the entropy of their value. -/

private theorem shannonEntropy_map_const_one {τ δ : Type*} [Fintype δ] (p : PMF τ) (g : τ → δ) :
    shannonEntropy (p.map fun b ↦ fun _ : Fin 1 ↦ g b) = shannonEntropy (p.map g) := by
  rw [show (fun b ↦ fun _ : Fin 1 ↦ g b) = Function.const (Fin 1) ∘ g from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ Function.const_injective]

private theorem shannonEntropy_map_snd_const {τ δ ε : Type*} [Fintype δ] [Fintype ε] (p : PMF τ)
    (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ (g b, fun _ : Fin 1 ↦ h b)) =
      shannonEntropy (p.map fun b ↦ (g b, h b)) := by
  rw [show (fun b ↦ (g b, fun _ : Fin 1 ↦ h b)) =
    Prod.map id (Function.const (Fin 1)) ∘ fun b ↦ (g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.injective_id.prodMap Function.const_injective)]

private theorem shannonEntropy_map_fst_const {τ δ ε : Type*} [Fintype δ] [Fintype ε] (p : PMF τ)
    (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ ((fun _ : Fin 1 ↦ g b), h b)) =
      shannonEntropy (p.map fun b ↦ (g b, h b)) := by
  rw [show (fun b ↦ ((fun _ : Fin 1 ↦ g b), h b)) =
    Prod.map (Function.const (Fin 1)) id ∘ fun b ↦ (g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.const_injective.prodMap Function.injective_id)]

private theorem shannonEntropy_map_snd_const_const {τ γ δ ε : Type*} [Fintype γ] [Fintype δ]
    [Fintype ε] (p : PMF τ) (f : τ → γ) (g : τ → δ) (h : τ → ε) :
    shannonEntropy (p.map fun b ↦ (f b, (fun _ : Fin 1 ↦ g b), fun _ : Fin 1 ↦ h b)) =
      shannonEntropy (p.map fun b ↦ (f b, g b, h b)) := by
  rw [show (fun b ↦ (f b, (fun _ : Fin 1 ↦ g b), fun _ : Fin 1 ↦ h b)) =
    Prod.map id (Prod.map (Function.const (Fin 1)) (Function.const (Fin 1))) ∘
      fun b ↦ (f b, g b, h b) from rfl, ← PMF.map_comp,
    shannonEntropy_map_of_injective _ _ (Function.injective_id.prodMap
      (Function.const_injective.prodMap Function.const_injective))]

/-- **Transfer entropy detects a direction that one-lag affine prediction misses.** There is a
joint law of two binary pairs $(I_0,J_0)$ and $(I_1,J_1)$ with identical one-time marginal laws.
Use histories of length one, encode the bits by zero and one, and measure transfer entropy in bits.

1. $T_{J\to I}=1$ and $T_{I\to J}=0$.
2. $\operatorname{Cov}(I_u,J_v)=0$ for all $u,v\in\{0,1\}$.
3. Some affine predictor of $I_1$ from $I_0$ has mean squared error at most that of every affine
   predictor of $I_1$ from $(I_0,J_0)$. Thus adding $J_0$ does not reduce the minimum error.

The witness constructed here uses three independent fair bits $B_0,B_1,B_2$:
$(I_0,J_0)=(B_0,B_0\oplus B_1)$ and $(I_1,J_1)=(B_1,B_1\oplus B_2)$, where $\oplus$ is XOR.

Source: T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464;
the text after Eq. (4) of arXiv:nlin/0001042v1 identifies the asymmetry.

Source: O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012),
e1002653, Abstract and Fig. 6, compare transfer entropy with cross-correlation and Granger
causality in simulations; the binary witness above is not taken from that study. -/
theorem exists_transferEntropy_directed_nonlinear :
    ∃ w : PMF (Fin 2 → Bool × Bool), w.map (· 0) = w.map (· 1) ∧
      transferEntropy (w.map fun x ↦ ((x 1).1, fun _ : Fin 1 ↦ (x 0).1, fun _ : Fin 1 ↦ (x 0).2)) =
        1 ∧
      transferEntropy (w.map fun x ↦ ((x 1).2, fun _ : Fin 1 ↦ (x 0).2, fun _ : Fin 1 ↦ (x 0).1)) =
        0 ∧
      (∀ u v : Fin 2, ∑ x, (w x).toReal * ((x u).1.toNat * (x v).2.toNat) =
        (∑ x, (w x).toReal * (x u).1.toNat) * ∑ x, (w x).toReal * (x v).2.toNat) ∧
      ∃ a₀ b₀ : ℝ, ∀ a b c : ℝ,
        ∑ x, (w x).toReal * ((x 1).1.toNat - a₀ - b₀ * (x 0).1.toNat) ^ 2 ≤
          ∑ x, (w x).toReal * ((x 1).1.toNat - a - b * (x 0).1.toNat - c * (x 0).2.toNat) ^ 2 := by
  refine ⟨xorWindow, ?_, ?_, ?_, ?_, 1 / 2, 0, fun a b c ↦ ?_⟩
  · simp only [xorWindow, PMF.map_comp]
    ext d
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      toReal_map_bits, toReal_map_bits]
    rcases d with ⟨d₁, d₂⟩
    cases d₁ <;> cases d₂ <;> simp [Fintype.sum_prod_type] <;> ring
  · rw [(transferEntropy_eq_cmi _).2.1, finiteConditionalMutualInformation_eq]
    simp only [xorWindow, PMF.map_comp, Function.comp_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, shannonEntropy_map_const_one, shannonEntropy_map_snd_const,
      shannonEntropy_map_fst_const, shannonEntropy_map_snd_const_const]
    simp only [shannonEntropy, toReal_map_bits, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [negMulLog_half, negMulLog_quarter]
    field_simp
    ring
  · rw [(transferEntropy_eq_cmi _).2.1, finiteConditionalMutualInformation_eq]
    simp only [xorWindow, PMF.map_comp, Function.comp_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, shannonEntropy_map_const_one, shannonEntropy_map_snd_const,
      shannonEntropy_map_fst_const, shannonEntropy_map_snd_const_const]
    simp only [shannonEntropy, toReal_map_bits, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [negMulLog_half, negMulLog_quarter, negMulLog_eighth]
    field_simp
    ring
  · intro u v
    simp only [sum_xorWindow]
    fin_cases u <;> fin_cases v <;> simp [Fintype.sum_prod_type] <;> norm_num
  · simp only [sum_xorWindow]
    simp [Fintype.sum_prod_type]
    nlinarith [sq_nonneg (1 / 2 - a - b / 2 - c / 2), sq_nonneg b, sq_nonneg c]

end InformationTheory
